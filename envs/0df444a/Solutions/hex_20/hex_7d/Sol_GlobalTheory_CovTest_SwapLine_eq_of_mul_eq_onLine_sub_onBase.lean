-- Prove2me | solution 1 for GlobalTheory.CovTest.SwapLine.eq_of_mul_eq_onLine_sub_onBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:04:10.849496+00:00
-- url     : https://prove2.me/submissions/d3e7e85e-0cec-424a-9b93-c39391e1ff7f

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSumSwap
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapRAevalIsHomogeneousFiveVars
import Theorems.hex_00.hex_56.Thm_GlobalTheory_CovTest_SwapLine_onLine_sub_onBase_eq
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open MvPolynomial GlobalTheory.ArInt
open GlobalTheory GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine
namespace GlobalTheory.CovTest.SwapLine
theorem _root_.solution (d : ℕ) (a b : ℤ) (F : MvPolynomial (Fin 5) ℝ)
    (h : (X 4 - X 0) * F = onLine d a b - onBase d a b) : F = (X 0 - X 3) * swapP d a b := by
  rw [onLine_sub_onBase_eq] at h
  have hne : (X 4 - X 0 : MvPolynomial (Fin 5) ℝ) ≠ 0 :=
    sub_ne_zero.2 fun e => absurd (X_injective e) (by decide)
  exact mul_left_cancel₀ hne (by rw [h]; ring)
end GlobalTheory.CovTest.SwapLine
