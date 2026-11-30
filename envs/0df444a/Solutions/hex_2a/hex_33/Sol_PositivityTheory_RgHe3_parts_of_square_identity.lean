-- Prove2me | solution 1 for PositivityTheory.RgHe3.parts_of_square_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:52:08.624625+00:00
-- url     : https://prove2.me/submissions/e814f19c-1eeb-4a9d-af0f-81219cf35db8

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_79.hex_da.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealScalarParts_PartsOfSquareIdentity
import Theorems.hex_6b.hex_de.Thm_PositivityTheory_RgHe3_RealScalarQuadraticForm_re_smul_self
import Theorems.hex_b0.hex_b2.Thm_PositivityTheory_RgHe3_RealScalarQuadraticForm_qf_eq
import Theorems.hex_3b.hex_ef.Thm_PositivityTheory_RgHe3_RealScalarQuadraticForm_split_sum
import Theorems.hex_81.hex_fd.Thm_PositivityTheory_RgHe3_RealScalarQuadraticForm_diag_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
namespace PositivityTheory.RgHe3
theorem _root_.solution : SqId → Parts := by
  intro hsq n ε M _ _ E hG hU μ ν κ S y hg hq
  obtain ⟨h1, h2, -⟩ := hsq n ε M E hG hU y
  rw [hg.cas, RealScalarQuadraticForm.re_smul_self] at h1 h2
  have hqf := RealScalarQuadraticForm.qf_eq (μ := μ) hg.wt
  rw [RealScalarQuadraticForm.split_sum (ε := ε)] at hqf
  have hd := RealScalarQuadraticForm.diag_le (ε := ε) hg.wt
  have hD : 0 ≤ ∑ a, ∑ b ∈ univ.filter (fun b => ε b ≠ ε a), ‖E a b y‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
  have hN : 0 ≤ nsq (ν - μ) := by
    unfold nsq dot
    exact Finset.sum_nonneg fun a _ => mul_self_nonneg _
  have hy : 0 < ‖y‖ ^ 2 := by
    have := norm_pos_iff.2 hg.ne
    positivity
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ hy
    nlinarith
  · refine le_of_mul_le_mul_right ?_ hy
    nlinarith
  · nlinarith
end PositivityTheory.RgHe3
