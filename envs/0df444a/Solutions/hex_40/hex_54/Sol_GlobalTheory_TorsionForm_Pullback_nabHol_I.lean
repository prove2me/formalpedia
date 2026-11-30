-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.nabHol_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:15.712969+00:00
-- url     : https://prove2.me/submissions/f607b531-96be-4343-8495-57e7add904bc

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Theorems.hex_92.hex_16.Thm_GlobalTheory_TorsionForm_Pullback_dz_smul_I
import Theorems.hex_28.hex_c7.Thm_GlobalTheory_TorsionForm_Pullback_dz_smul_I_scalar
import Theorems.hex_c8.hex_37.Thm_GlobalTheory_TorsionForm_Pullback_hor_I

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)
variable (s : Pt E g → Ext (n + n + g)) (Q : Pt E g)
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution (v : E) : nabHol τ h s Q (Complex.I • v) = Complex.I • nabHol τ h s Q v := by
  simp only [nabHol, pointDifference, hor_I, dz_smul_I, dz_smul_I_scalar, smul_eq_mul, mul_smul, smul_add]
end GlobalTheory.TorsionForm.Pullback
