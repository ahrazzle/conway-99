"""Run with python3 -I -B test_level_seven_certificate_inputs.py beside the certificates."""

import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from level_seven_standalone_verify import (  # noqa: E402
    compute_level7_eta_basis,
    run_all_checks,
    verify_certificate_dict,
)


def name(rank):
    return f"level-seven-certificate-{rank}.json"


def require_rejection(label, error, call, *args):
    try:
        call(*args)
    except error:
        return
    raise AssertionError(f"Invalid certificate accepted ({label})")


def mutations(base, sparse):
    for key in ("rank", "order", "limits", "weights"):
        yield f"missing {key}", {k: v for k, v in base.items() if k != key}
    yield "extra key", dict(base, floor=0)
    yield "non-object", []
    for rank in (-2, 29, 34, True, "30", json.loads("30.0")):
        yield f"rank {rank!r}", dict(base, rank=rank)
    for order in (10, 15, True, "14", json.loads("14.0")):
        yield f"order {order!r}", dict(base, order=order)
    for value in (True, 0, None, "false"):
        yield f"base sparse {value!r}", dict(base, sparse=value)
    yield "missing sparse flag", {k: v for k, v in sparse.items() if k != "sparse"}
    for value in (False, 1, "true"):
        yield f"sparse {value!r}", dict(sparse, sparse=value)

    # Matching multipliers on the mass and a fictitious upper bound
    # would cancel every column without using the theta estimates.
    for tag in ("bound_L0", "zero_L0", "bound_L-15", "zero_L00"):
        yield tag, dict(base, weights={"mass_L": "1", tag: "1"})
    yield "empty limits and fictitious mass bound", dict(
        base, limits={}, weights={"mass_L": "1", "bound_L0": "1"}
    )
    for limits in ([], {}, {"7": 990}, {"8": 148995}, {"7": 990, "8": 148995, "1": 0}):
        yield f"limits {limits!r}", dict(base, limits=limits)
    for key, value in (("7", 989), ("8", 148996), ("7", "990"), ("8", json.loads("148995.0"))):
        yield f"limit {key} {value!r}", dict(base, limits={**base["limits"], key: value})
    # Perturb the two bounds so the old weighted right hand side is unchanged.
    yield "compensating limits", dict(base, limits={"7": 990+89, "8": 148995-1075})

    for old, new in (("zero_L1", "bound_L1"), ("bound_L8", "zero_L8"),
                     ("zero_L2", "zero_L02"), ("bound_L7", "bound_L+7"),
                     ("K1", "K01"), ("K1", "K15"), ("K1", "K0"),
                     ("L10", "L010"), ("L10", "L15"), ("L10", "L0"),
                     ("L10", ""), ("K1", 1)):
        weights = base["weights"].copy()
        weights[new] = weights.pop(old)
        yield f"alias {new!r}", dict(base, weights=weights)
    for value in ("-1", "0", "1/0", "+1/49408089", " 1/49408089", "2/98816178",
                  "1/49408089 ", "2/49408089", "9"*129, True, 1, None, []):
        yield f"weight {value!r}", dict(base, weights={**base["weights"], "L10": value})
    yield "empty weights", dict(base, weights={})
    yield "list weights", dict(base, weights=[])
    yield "cancels at zero", dict(base, weights={"mass_L": "1", "mass_L_rev": "1"})


def check_inputs():
    files = {r: (HERE / name(r)).read_bytes() for r in (28, 30, 32)}
    basis = compute_level7_eta_basis(14)[3]
    base, sparse = json.loads(files[30]), json.loads(files[32])
    # Current writer emits explicit false. Earlier base files omit the field.
    for candidate in (base, dict(base, sparse=False), sparse):
        result = verify_certificate_dict(candidate, basis)
        if result["verified"] is not True or result["rhs"] != "1":
            raise AssertionError("Positive control failed")
    count = 0
    for label, cert in mutations(base, sparse):
        require_rejection(label, ValueError, verify_certificate_dict, cert, basis)
        count += 1

    with TemporaryDirectory() as temp:
        folder = Path(temp)
        for rank, raw in files.items():
            (folder / name(rank)).write_bytes(raw)
        report = run_all_checks(folder)
        if set(report["committed_certificates"]) != {name(r) for r in files}:
            raise AssertionError("Rank coverage changed")
        for rank, raw in files.items():
            path = folder / name(rank)
            path.unlink()
            require_rejection(f"missing {rank}", FileNotFoundError, run_all_checks, folder)
            count += 1
            path.write_bytes(raw)
        extra = folder / name(34)
        extra.write_bytes(files[30])
        require_rejection("unexpected file", ValueError, run_all_checks, folder)
        count += 1
        extra.unlink()
        path = folder / name(30)
        for label, raw in (
            ("valid certificate in wrong file", files[28]),
            ("duplicate rank", b'{"rank":28,' + files[30][1:]),
            ("duplicate limit", files[30].replace(b'"7":', b'"7":1,"7":')),
            ("duplicate weight", files[30].replace(b'"L10":', b'"L10":"2","L10":')),
            ("oversized input", files[30] + b" "*65536),
            ("invalid encoding", files[30] + b"\xff"),
        ):
            path.write_bytes(raw)
            require_rejection(label, ValueError, run_all_checks, folder)
            count += 1
        path.unlink()
        if os.name == "posix":
            path.symlink_to(HERE / name(30))
            require_rejection("symlink", ValueError, run_all_checks, folder)
            count += 1
            path.unlink()
            os.mkfifo(path)
            require_rejection("pipe", ValueError, run_all_checks, folder)
            count += 1
            path.unlink()
        path.mkdir()
        require_rejection("directory", ValueError, run_all_checks, folder)
        count += 1
    if count < 30:
        raise AssertionError("Missing input cases")
    return count


def test_certificate_inputs():
    check_inputs()


if __name__ == "__main__":
    print(f"Rejected {check_inputs()} altered inputs. Positive controls passed.")
