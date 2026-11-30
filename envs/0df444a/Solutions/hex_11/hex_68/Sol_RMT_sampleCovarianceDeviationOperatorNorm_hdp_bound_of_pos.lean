-- Prove2me | solution 1 for RMT.sampleCovarianceDeviationOperatorNorm_hdp_bound_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:22.451687+00:00
-- url     : https://prove2.me/submissions/fbd28c21-6a23-4382-8e3c-3d5beb975fb9

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_33.hex_76.Thm_RMT_hdpHansonWrightConstant_pos
import Theorems.hex_a9.hex_d9.Thm_RMT_probability_le_of_tail_real_le
import Theorems.hex_fc.hex_49.Thm_RMT_sampleCovarianceDeviationOperatorNorm_tail_le_of_row_subgaussian
import Theorems.hex_b7.hex_27.Thm_RMT_sampleCovarianceDeviation_tail_prefactor_le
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
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ) (hK : 0 < K) :
    ∀ t : ℝ, 0 ≤ t →
      (μ {ω |
        sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) ≤
          2 * sampleCovarianceDeviationHdpScale m n K t}).toReal ≥
        1 - 2 * exp (-(t ^ 2)) := by
  intro t _ht
  let u : ℝ := sampleCovarianceDeviationHdpScale m n K t
  have hmR_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnR_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq_pos :
      0 < 4 * hdpHansonWrightConstant * (17 * (n : ℝ) + t ^ 2) := by
    have h17n_pos : 0 < 17 * (n : ℝ) := mul_pos (by norm_num) hnR_pos
    have hsum_pos : 0 < 17 * (n : ℝ) + t ^ 2 := by nlinarith [sq_nonneg t]
    exact mul_pos (mul_pos (by norm_num) hdpHansonWrightConstant_pos) hsum_pos
  have hdiv_pos :
      0 < (4 * hdpHansonWrightConstant * (17 * (n : ℝ) + t ^ 2)) / (m : ℝ) :=
    div_pos hq_pos hmR_pos
  have hu : 0 < u := by
    dsimp [u, sampleCovarianceDeviationHdpScale]
    exact mul_pos (sq_pos_of_pos hK) (add_pos (sqrt_pos.mpr hdiv_pos) hdiv_pos)
  have htail :=
    sampleCovarianceDeviationOperatorNorm_tail_le_of_row_subgaussian
      (m := m) (n := n) hm hn (A := A) (μ := μ) hA
      (K := K) (u := u) hK_def hK hu
  have htail_bound :
      (μ {ω | 2 * u < sampleCovarianceDeviationOperatorNorm (randomMatrix A ω)}).toReal ≤
        2 * exp (-(t ^ 2)) := by
    exact htail.trans
      (by
        simpa [u] using
          sampleCovarianceDeviation_tail_prefactor_le (m := m) (n := n) hm (K := K) (t := t) hK)
  have hprob :=
    probability_le_of_tail_real_le
      (μ := μ) (X := fun ω => sampleCovarianceDeviationOperatorNorm (randomMatrix A ω))
      (B := 2 * u) (δ := 2 * exp (-(t ^ 2))) htail_bound
  simpa [u] using hprob
end RMT
