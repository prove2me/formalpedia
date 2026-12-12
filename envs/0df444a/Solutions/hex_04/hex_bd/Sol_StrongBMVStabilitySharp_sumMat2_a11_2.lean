-- Prove2me | solution 2 for StrongBMVStabilitySharp.sumMat2_a11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:42:47.465851+00:00
-- url     : https://prove2.me/submissions/c32852f1-c014-4e6a-9b58-d965f906f51c

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (f : Nat → Mat2) :
    (sumMat2 n f).a11 = sumInt n (fun i => (f i).a11) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumMat2, sumInt, ← ih]
    rfl
