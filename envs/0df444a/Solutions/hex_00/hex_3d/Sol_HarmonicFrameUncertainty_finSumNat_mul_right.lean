-- Prove2me | solution 1 for HarmonicFrameUncertainty.finSumNat_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:45:54.917927+00:00
-- url     : https://prove2.me/submissions/4040ab7c-b2c7-40e0-a8c7-ed25103ad808

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (c : Nat) :
    ∀ (n : Nat) (f : Fin n -> Nat),
      finSumNat n (fun i => f i * c) = finSumNat n f * c := by
  intro n
  induction n with
  | zero => intro f; simp [finSumNat]
  | succ n ih => intro f; simp only [finSumNat]; rw [ih (fun i => f i.castSucc)]; rw [Nat.add_mul]
