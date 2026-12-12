-- Prove2me | solution 1 for HarmonicFrameUncertainty.finSumNat_le_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:45:55.033542+00:00
-- url     : https://prove2.me/submissions/26299b45-ce74-4f9a-bb24-f354fcbdbb25

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution :
    ∀ (n : Nat) (f g : Fin n -> Nat),
      (∀ i, f i ≤ g i) → finSumNat n f ≤ finSumNat n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
    simp only [finSumNat]
    have ih := solution n (fun i => f i.castSucc) (fun i => g i.castSucc)
      (fun i => h i.castSucc)
    have hlast := h ⟨n, Nat.lt_succ_self n⟩
    omega
