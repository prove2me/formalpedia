-- Prove2me | Definitions.hex_78.hex_b6.Def_SscInverseSeed
-- name    : SscInverseSeed
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:11.164373+00:00
-- url     : https://prove2.me/theorems/78b6af26-d6b0-5361-8091-3f762639ef9e
-- title:
--   A residue-field seed for Newton inversion
-- statement:
--   Repeated squaring constructs the exponent needed to invert each nonzero residue-field element before Newton lifting.

import Definitions.hex_5b.hex_6e.Def_SscRingInverse

namespace Ssc.D1.FrobeniusSeed

def accumulate {A} (ops : RingCode A) (x : A) (n : ℕ) (start : A) : A :=
  Nat.rec start (fun _ z => ops.mul (ops.mul z z) x) n

def seed {A} (ops : RingCode A) (one x : A) (d : ℕ) : A :=
  let z := accumulate ops x d one
  ops.mul z z

end Ssc.D1.FrobeniusSeed


