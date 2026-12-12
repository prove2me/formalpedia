-- Prove2me | solution 2 for HarmonicFrameUncertainty.finSumNat_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:46:11.832376+00:00
-- url     : https://prove2.me/submissions/08d1f1b0-2610-421d-82e9-7b7a69f6cc55

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (c : Nat) :
    ∀ (n : Nat) (f : Fin n -> Nat),
      finSumNat n (fun i => f i * c) = finSumNat n f * c
  | 0, _ => by simp [finSumNat]
  | n + 1, f => by
    simp only [finSumNat, solution c n (fun i => f i.castSucc), Nat.add_mul]
