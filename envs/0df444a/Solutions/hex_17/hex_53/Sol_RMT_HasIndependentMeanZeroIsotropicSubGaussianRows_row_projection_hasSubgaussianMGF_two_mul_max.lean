-- Prove2me | solution 1 for RMT.HasIndependentMeanZeroIsotropicSubGaussianRows.row_projection_hasSubgaussianMGF_two_mul_max
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:01.093032+00:00
-- url     : https://prove2.me/submissions/4eaa2bae-ed09-438e-92aa-d98e28e1b17b

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_8d.hex_60.Thm_RMT_row_inner_hasSubgaussianMGF_of_max_row_psi2
import Theorems.hex_24.hex_82.Thm_HansonWright_hasSubgaussianMGF_mono_param
import Theorems.hex_ab.hex_de.Thm_hasSubgaussianMGF_mono_param


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
namespace HasIndependentMeanZeroIsotropicSubGaussianRows
theorem _root_.solution
    {m n : ℕ} {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} {K : ℝ}
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ)
    (i : Fin m) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    HasSubgaussianMGF (fun ω => inner ℝ (randomMatrixRowVector A i ω) x)
      ⟨(2 * K) ^ 2, sq_nonneg (2 * K)⟩ μ := by
  have hbase :=
    row_inner_hasSubgaussianMGF_of_max_row_psi2
      (A := A) (μ := μ) hK_def hA.finite_row_psi2 i hx
  refine hasSubgaussianMGF_mono_param hbase ?_
  change K ^ 2 ≤ (2 * K) ^ 2
  nlinarith [sq_nonneg K]
end HasIndependentMeanZeroIsotropicSubGaussianRows
end RMT
