-- Prove2me | solution 1 for RMT.matrixSingularValue_sq_bounds_of_sampleCovarianceDeviationOperatorNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:51.831966+00:00
-- url     : https://prove2.me/submissions/2da8e9e4-d7d5-4627-b143-bb1202334ae0

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_be.hex_b7.Thm_RMT_abs_inv_mul_sq_matrixSingularValue_sub_one_le_sampleCovarianceDeviationOperatorNorm

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution
    {m n k : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    {δ : ℝ} (hδ : sampleCovarianceDeviationOperatorNorm A ≤ δ) (hk : k < n) :
    (m : ℝ) * (1 - δ) ≤ matrixSingularValue A k ^ 2 ∧
      matrixSingularValue A k ^ 2 ≤ (m : ℝ) * (1 + δ) := by
  have hmR_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have habs :=
    (abs_inv_mul_sq_matrixSingularValue_sub_one_le_sampleCovarianceDeviationOperatorNorm
      (m := m) (n := n) (k := k) A hk).trans hδ
  have hbounds := abs_le.mp habs
  constructor
  · have hlower : 1 - δ ≤ (m : ℝ)⁻¹ * matrixSingularValue A k ^ 2 := by
      linarith
    calc
      (m : ℝ) * (1 - δ) ≤
          (m : ℝ) * ((m : ℝ)⁻¹ * matrixSingularValue A k ^ 2) :=
        mul_le_mul_of_nonneg_left hlower hmR_pos.le
      _ = matrixSingularValue A k ^ 2 := by
        field_simp [hmR_pos.ne']
  · have hupper : (m : ℝ)⁻¹ * matrixSingularValue A k ^ 2 ≤ 1 + δ := by
      linarith
    calc
      matrixSingularValue A k ^ 2 =
          (m : ℝ) * ((m : ℝ)⁻¹ * matrixSingularValue A k ^ 2) := by
        field_simp [hmR_pos.ne']
      _ ≤ (m : ℝ) * (1 + δ) :=
        mul_le_mul_of_nonneg_left hupper hmR_pos.le
end RMT
