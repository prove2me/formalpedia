-- Prove2me | solution 2 for HarmonicFrameUncertainty.finSumNat_le_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:45:55.776679+00:00
-- url     : https://prove2.me/submissions/e7f34518-a08d-48a8-8d2f-a29bf2c564fb

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution :
    ∀ (n : Nat) (f g : Fin n -> Nat),
      (∀ i, f i ≤ g i) → finSumNat n f ≤ finSumNat n g := by
  intro n
  induction n with
  | zero => intro f g _; simp [finSumNat]
  | succ n ih =>
    intro f g h
    simp only [finSumNat]
    exact Nat.add_le_add (ih _ _ (fun i => h _)) (h _)
