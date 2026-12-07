-- Prove2me | solution 1 for GlobalTheory.SecForm.sesq_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:24:51.512837+00:00
-- url     : https://prove2.me/submissions/c40e3116-7f0b-4dec-8ee7-eac79b3cb61b

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_17.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOfValuesSesq
import Theorems.hex_f9.hex_d7.Thm_GlobalTheory_SecForm_coordVec_expand
import Theorems.hex_98.hex_2d.Thm_GlobalTheory_SecForm_sesq_sum_left
import Theorems.hex_7a.hex_8a.Thm_GlobalTheory_SecForm_sesq_sum_right
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.SecForm
namespace GlobalTheory.SecForm
theorem _root_.solution {n : ℕ} {α : V n → V n → ℂ} (hα : IsSesq α) (x y : V n) :
    α x y = ∑ a, ∑ b, α (coordVec a) (coordVec b) * (x a * conj (y b)) := by
  calc α x y = α (∑ a, x a • coordVec a) (∑ b, y b • coordVec b) := by
        rw [← coordVec_expand x, ← coordVec_expand y]
    _ = _ := by
        rw [sesq_sum_left hα]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sesq_sum_right hα, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
end GlobalTheory.SecForm
