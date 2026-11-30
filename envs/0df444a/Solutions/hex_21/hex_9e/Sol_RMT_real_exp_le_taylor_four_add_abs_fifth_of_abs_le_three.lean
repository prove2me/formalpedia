-- Prove2me | solution 1 for RMT.real_exp_le_taylor_four_add_abs_fifth_of_abs_le_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:01:42.34416+00:00
-- url     : https://prove2.me/submissions/904e4d7d-9fb7-48db-9160-898b11a29771

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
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
theorem _root_.solution {u : ℝ}
    (hu : |u| ≤ 3) :
    Real.exp u ≤ (∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ)) + |u| ^ 5 / 60 := by
  have hcomplex :
      ‖Complex.exp (u : ℂ) -
          ∑ m ∈ Finset.range 5, (u : ℂ) ^ m / (m.factorial : ℂ)‖ ≤
        ‖(u : ℂ)‖ ^ 5 / (Nat.factorial 5 : ℝ) * 2 := by
    apply Complex.exp_bound'
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
    nlinarith [abs_nonneg u, hu]
  have hcast :
      ((Real.exp u - ∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ) : ℝ) : ℂ) =
        Complex.exp (u : ℂ) -
          ∑ m ∈ Finset.range 5, (u : ℂ) ^ m / (m.factorial : ℂ) := by
    simp [Complex.ofReal_exp, Complex.ofReal_sum, Complex.ofReal_pow]
  have hreal_abs :
      |Real.exp u - ∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ)| ≤
        |u| ^ 5 / (Nat.factorial 5 : ℝ) * 2 := by
    rw [← Real.norm_eq_abs]
    rw [← Complex.norm_real
      (Real.exp u - ∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ))]
    rw [hcast]
    simpa [Complex.norm_real, Real.norm_eq_abs] using hcomplex
  have hupper := (abs_sub_le_iff.mp hreal_abs).1
  calc
    Real.exp u ≤ (∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ)) +
        |u| ^ 5 / (Nat.factorial 5 : ℝ) * 2 := by
          linarith
    _ = (∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ)) + |u| ^ 5 / 60 := by
          ring
end RMT
