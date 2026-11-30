-- Prove2me | solution 1 for GaussianLipConcen.mollify_linear_growth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:56:03.382449+00:00
-- url     : https://prove2.me/submissions/db1d79fa-12f0-48ca-befb-80926bc7cd28

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_bf.hex_47.Thm_P2M_GaussianLipConcen_mollify_lipschitzWith__286a1fb1a2c2
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
import Theorems.hex_a7.hex_26.Thm_P2M_GaussianSobolev_mollify_dist_le_of_lipschitz__0119ffd1fd8a
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GaussianLipConcen
theorem _root_.solution {f : 𝔼 → ℝ} {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf : LipschitzWith L f) (x : 𝔼) :
    |mollify ε f x| ≤ |f 0| + L * Real.sqrt n + L * ‖x‖ := by
  have h_lip := mollify_lipschitzWith' hε hf
  have h1 : dist (mollify ε f x) (mollify ε f 0) ≤ L * dist x 0 := h_lip.dist_le_mul x 0
  simp only [dist_zero_right] at h1
  rw [dist_eq_norm] at h1
  have h2 : dist (mollify ε f 0) (f 0) ≤ L * ε * Real.sqrt n :=
    mollify_dist_le_of_lipschitz' hε hf 0
  have h3 : L * ε * Real.sqrt n ≤ L * Real.sqrt n := by
    calc L * ε * Real.sqrt n = L * Real.sqrt n * ε := by ring
      _ ≤ L * Real.sqrt n * 1 := by apply mul_le_mul_of_nonneg_left hε1; positivity
      _ = L * Real.sqrt n := by ring
  have h4 : |mollify ε f 0 - f 0| ≤ L * Real.sqrt n := by
    calc |mollify ε f 0 - f 0| = dist (mollify ε f 0) (f 0) := by rw [Real.dist_eq]
      _ ≤ L * ε * Real.sqrt n := h2
      _ ≤ L * Real.sqrt n := h3
  calc |mollify ε f x| = |mollify ε f x - mollify ε f 0 + (mollify ε f 0 - f 0) + f 0| := by ring_nf
    _ ≤ |mollify ε f x - mollify ε f 0| + |mollify ε f 0 - f 0| + |f 0| := by
        calc |mollify ε f x - mollify ε f 0 + (mollify ε f 0 - f 0) + f 0|
            ≤ |mollify ε f x - mollify ε f 0 + (mollify ε f 0 - f 0)| + |f 0| := abs_add_le _ _
          _ ≤ |mollify ε f x - mollify ε f 0| + |mollify ε f 0 - f 0| + |f 0| := by
              linarith [abs_add_le (mollify ε f x - mollify ε f 0) (mollify ε f 0 - f 0)]
    _ ≤ L * ‖x‖ + L * Real.sqrt n + |f 0| := by
        rw [Real.norm_eq_abs] at h1
        linarith [h1, h4]
    _ = |f 0| + L * Real.sqrt n + L * ‖x‖ := by ring
end GaussianLipConcen
