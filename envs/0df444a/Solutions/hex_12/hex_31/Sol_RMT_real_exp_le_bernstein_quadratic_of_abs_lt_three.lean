-- Prove2me | solution 1 for RMT.real_exp_le_bernstein_quadratic_of_abs_lt_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:09.550136+00:00
-- url     : https://prove2.me/submissions/89f2daa7-a2f2-4744-afd1-a8ea2f9885d8

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_21.hex_9e.Thm_RMT_real_exp_le_taylor_four_add_abs_fifth_of_abs_le_three
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {u : ℝ} (hu : |u| < 3) :
    Real.exp u ≤ 1 + u + (u ^ 2 / 2) / (1 - |u| / 3) := by
  have htaylor := real_exp_le_taylor_four_add_abs_fifth_of_abs_le_three (le_of_lt hu)
  have hpoly :
      (∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ)) + |u| ^ 5 / 60 ≤
        1 + u + (u ^ 2 / 2) / (1 - |u| / 3) := by
    by_cases hu_nonneg : 0 ≤ u
    · have habs : |u| = u := abs_of_nonneg hu_nonneg
      have hdenpos : 0 < 1 - u / 3 := by
        have hu_lt : u < 3 := by simpa [habs] using hu
        linarith
      rw [habs]
      norm_num [Finset.sum_range_succ, Nat.factorial]
      have htail :
          u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 60 ≤
            (u ^ 2 / 2) / (1 - u / 3) := by
        rw [le_div_iff₀ hdenpos]
        ring_nf
        have hquad : 0 ≤ 5 - u + 2 * u ^ 2 := by
          nlinarith [sq_nonneg (u - 1 / 4)]
        nlinarith [mul_nonneg (sq_nonneg (u ^ 2)) hquad]
      linarith
    · have hu_nonpos : u ≤ 0 := le_of_lt (not_le.mp hu_nonneg)
      have habs : |u| = -u := abs_of_nonpos hu_nonpos
      have hneg_lt : -u < 3 := by
        have h := (abs_lt.mp hu).1
        linarith
      have hdenpos : 0 < 1 - (-u) / 3 := by linarith
      rw [habs]
      norm_num [Finset.sum_range_succ, Nat.factorial]
      let v : ℝ := -u
      have hv_nonneg : 0 ≤ v := by simp [v, hu_nonpos]
      have hv_lt : v < 3 := by simpa [v] using hneg_lt
      have hv_le : v ≤ 3 := hv_lt.le
      have hdenpos_v : 0 < 1 - v / 3 := by linarith
      have htail_v :
          v ^ 2 / 2 - v ^ 3 / 6 + v ^ 4 / 24 + v ^ 5 / 60 ≤
            (v ^ 2 / 2) / (1 - v / 3) := by
        rw [le_div_iff₀ hdenpos_v]
        ring_nf
        have hv_sq_le_three_mul : v ^ 2 ≤ 3 * v := by
          nlinarith [mul_nonneg hv_nonneg (sub_nonneg.mpr hv_le)]
        have hv_sq_le : v ^ 2 ≤ 9 := by nlinarith
        have hv_cube_nonneg : 0 ≤ v ^ 3 := by
          nlinarith [mul_nonneg hv_nonneg (sq_nonneg v)]
        have hfactor : 0 ≤ 120 - 35 * v - v ^ 2 + 2 * v ^ 3 := by
          nlinarith
        nlinarith [mul_nonneg (mul_nonneg hv_nonneg (sq_nonneg v)) hfactor]
      have htail_raw :
          (-u) ^ 2 / 2 - (-u) ^ 3 / 6 + (-u) ^ 4 / 24 + (-u) ^ 5 / 60 ≤
            ((-u) ^ 2 / 2) / (1 - (-u) / 3) := by
        simpa [v] using htail_v
      have htail_simpl :
          u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + (-u) ^ 5 / 60 ≤
            (u ^ 2 / 2) / (1 - -u / 3) := by
        ring_nf at htail_raw ⊢
        exact htail_raw
      nlinarith [htail_simpl]
  exact htaylor.trans hpoly
end RMT
