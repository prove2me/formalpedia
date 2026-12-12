-- Prove2me | solution 1 for StrongBMVStabilitySharp.sumInt_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:42:38.088189+00:00
-- url     : https://prove2.me/submissions/afe437d2-e559-4d95-8455-11b7fc2c2098

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumInt, sumInt, ih (fun i hi => h i (by omega)), h n (by omega)]
