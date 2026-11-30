-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz.sq_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:29:44.360495+00:00
-- url     : https://prove2.me/submissions/33f4e048-b61a-4728-98db-b92609c7d6f1

import Mathlib
import Definitions.hex_f5.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DotVecMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz
theorem _root_.solution {ck ch : ℂ} {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (h1 : ‖ck - ch‖ ^ 2 ≤ 4 * δ ^ 2 * a * b) (h2 : ‖ch‖ ^ 2 ≤ a * b) :
    |‖ck‖ ^ 2 - ‖ch‖ ^ 2| ≤ 5 * δ * (a * b) := by
  have hP : 0 ≤ a * b := mul_nonneg ha hb
  have hxe := abs_norm_sub_norm_le ck ch
  have hd := norm_nonneg (ck - ch)
  have he := norm_nonneg ch
  have hx := norm_nonneg ck
  have hde : ‖ck - ch‖ * ‖ch‖ ≤ 2 * δ * (a * b) := by
    by_contra H
    push Not at H
    have h3 := mul_self_lt_mul_self (by positivity) H
    have h4 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    nlinarith
  have h5 : 0 ≤ δ * (1 / 4 - δ) * (a * b) := mul_nonneg (mul_nonneg hδ (sub_nonneg.2 hδ1)) hP
  rw [abs_le] at hxe ⊢
  have u1 := mul_le_mul_of_nonneg_right hxe.2 (add_nonneg hx he)
  have u2 := mul_le_mul_of_nonneg_left (show ‖ck‖ ≤ ‖ch‖ + ‖ck - ch‖ by linarith [hxe.2]) hd
  have l1 := mul_le_mul_of_nonneg_right (show ‖ch‖ - ‖ck‖ ≤ ‖ck - ch‖ by linarith [hxe.1]) (add_nonneg he hx)
  constructor <;> nlinarith
end PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz
