-- Prove2me | solution 1 for StrongBMVStabilitySharp.sumMat2_a11
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:42:39.302235+00:00
-- url     : https://prove2.me/submissions/45f08101-cf31-4636-8ea3-2773f92c3359

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (f : Nat → Mat2) :
    (sumMat2 n f).a11 = sumInt n (fun i => (f i).a11) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumMat2, sumInt, Mat2.add, ih]
