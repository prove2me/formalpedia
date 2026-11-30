-- Prove2me | solution 1 for RMT.matrixOperatorNorm_tail_le_of_max_psi2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:16.225602+00:00
-- url     : https://prove2.me/submissions/2698e70c-6e63-4d34-beba-6ec8e046256e

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_28.hex_57.Thm_RMT_entry_hasSubgaussianMGF_two_mul_max
import Theorems.hex_65.hex_c1.Thm_RMT_matrixOperatorNorm_tail_le_of_entrywise_subgaussian
import Theorems.hex_43.hex_16.Thm_RMT_HasIndependentMeanZeroSubGaussianUpperTriangle_finite_psi2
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
theorem _root_.solution {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroSubGaussianEntries A μ) {K u : ℝ}
    (hK_def : K = maxMatrixEntrySubGaussianPsi2Norm A μ) (hK : 0 < K) (hu : 0 < u) :
    (μ {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)}).toReal ≤
      2 * 17 ^ (m + n) * exp (-u ^ 2 / (8 * K ^ 2)) := by
  have hK2 : 0 < 2 * K := by nlinarith
  have htail :=
    matrixOperatorNorm_tail_le_of_entrywise_subgaussian
      (A := A) (μ := μ) (K := 2 * K) (u := u) hm hn hK2 hA.independent
      (fun i j => entry_hasSubgaussianMGF_two_mul_max hK_def hK hA.finite_psi2 i j) hu
  have hden : 2 * (2 * K) ^ 2 = 8 * K ^ 2 := by ring
  simpa [hden] using htail
end RMT
