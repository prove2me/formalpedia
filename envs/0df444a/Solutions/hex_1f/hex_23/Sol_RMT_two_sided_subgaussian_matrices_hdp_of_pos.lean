-- Prove2me | solution 1 for RMT.two_sided_subgaussian_matrices_hdp_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:29:00.4827+00:00
-- url     : https://prove2.me/submissions/a1af7e7f-5481-4a36-96d7-004e055d59ff

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_89.hex_6f.Thm_RMT_HasIndependentMeanZeroIsotropicSubGaussianRows_max_row_psi2_sq_lower
import Theorems.hex_03.hex_78.Thm_RMT_sampleCovarianceDeviationHdpScale_le_max_hdp_radius
import Theorems.hex_da.hex_04.Thm_RMT_singular_value_sandwich_probability_of_sampleCovarianceDeviationHdpScale
import Theorems.hex_13.hex_96.Thm_RMT_twoSidedSubgaussianMatricesConstant_pos
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    two_sided_subgaussian_matrices_hdp A μ := by
  intro hA
  refine ⟨twoSidedSubgaussianMatricesConstant, twoSidedSubgaussianMatricesConstant_pos, ?_⟩
  intro K hK_def hK t ht
  let B : ℝ := twoSidedSubgaussianMatricesConstant * K ^ 2 * (√(n : ℝ) + t)
  have hB_nonneg : 0 ≤ B := by
    have hS_nonneg : 0 ≤ √(n : ℝ) + t := by positivity
    dsimp [B]
    exact mul_nonneg
      (mul_nonneg twoSidedSubgaussianMatricesConstant_pos.le (sq_nonneg K)) hS_nonneg
  have hK_lower :
      1 / (4 * exp 1 ^ 2) ≤ K ^ 2 :=
    hA.max_row_psi2_sq_lower hm hn hK_def hK
  have hscale :
      2 * sampleCovarianceDeviationHdpScale m n K t ≤
        max (B / √(m : ℝ)) ((B / √(m : ℝ)) ^ 2) := by
    simpa [B, mul_assoc, mul_left_comm, mul_comm] using
      sampleCovarianceDeviationHdpScale_le_max_hdp_radius
        (m := m) (n := n) hm (K := K) (t := t) hK ht hK_lower
  simpa [B, mul_assoc, mul_left_comm, mul_comm] using
    singular_value_sandwich_probability_of_sampleCovarianceDeviationHdpScale
      (m := m) (n := n) hm hn (A := A) (μ := μ) hA hK_def hK hB_nonneg ht hscale
end RMT
