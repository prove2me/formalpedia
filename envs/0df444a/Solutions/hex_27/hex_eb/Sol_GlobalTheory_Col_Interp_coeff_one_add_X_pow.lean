-- Prove2me | solution 1 for GlobalTheory.Col.Interp.coeff_one_add_X_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:41:22.826008+00:00
-- url     : https://prove2.me/submissions/f25af92d-8952-4e1a-9811-62cbb46e1c93

import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_3c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_XMulMemSpanOfColemanLevels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Interp
variable {R : Type} [CommRing R]
namespace GlobalTheory.Col.Interp
theorem _root_.solution (n k : ℕ) : coeff k ((1 + X : PowerSeries R) ^ n) = (n.choose k : R) := by
  have : ((1 + X : PowerSeries R) ^ n) = (((1 + Polynomial.X : Polynomial R) ^ n : Polynomial R) : PowerSeries R) := by
    simp
  rw [this, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
end GlobalTheory.Col.Interp
