-- Prove2me | solution 1 for GlobalTheory.T.integral_product_fubini_complex_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:07:25.407611+00:00
-- url     : https://prove2.me/submissions/ad1175d5-b961-4c09-aa9a-b7f17f59e994

import Mathlib
import Definitions.hex_48.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralProductFubiniComplexLine
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_d9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralProductFubiniComplexLineStatement
import Theorems.hex_7f.hex_f1.Thm_GlobalTheory_BcUnique_integral_eq_integral_last_head
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ f : V (1 + 1) → ℝ, Integrable f → ∫ x, f x = ∫ w : ℂ, ∫ v : V 1, f (appendV 1 1 (v, EuclideanSpace.single 0 w)) := by
  first | exact @GlobalTheory.BcUnique.integral_eq_integral_last_head | exact GlobalTheory.BcUnique.integral_eq_integral_last_head | (intros; apply GlobalTheory.BcUnique.integral_eq_integral_last_head <;> assumption)
end _root_.GlobalTheory.T
