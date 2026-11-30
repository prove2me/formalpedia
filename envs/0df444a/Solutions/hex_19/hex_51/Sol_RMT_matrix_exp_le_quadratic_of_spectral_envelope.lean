-- Prove2me | solution 1 for RMT.matrix_exp_le_quadratic_of_spectral_envelope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:09.158928+00:00
-- url     : https://prove2.me/submissions/455ab654-5679-48e1-a8d3-c00b27f0d055

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_d2.hex_1e.Thm_Matrix_loewner_functionalCalculus_order_hdp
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
theorem _root_.solution {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {K l g : ℝ}
    (hA : A.IsHermitian) (hK : 0 ≤ K) (hAnorm : ‖A‖ ≤ K)
    (hscalar : ∀ x : ℝ, |x| ≤ K → Real.exp (l * x) ≤ 1 + l * x + g * x ^ 2) :
    NormedSpace.exp (l • A) ≤ 1 + l • A + g • A ^ 2 := by
  have hcfc :
      hA.cfc (fun x : ℝ => Real.exp (l * x)) ≤
        hA.cfc (fun x : ℝ => 1 + l * x + g * x ^ 2) :=
    Matrix.loewner_functionalCalculus_order_hdp hA hK hscalar hAnorm
  have hleft :
      hA.cfc (fun x : ℝ => Real.exp (l * x)) = NormedSpace.exp (l • A) := by
    rw [← hA.cfc_eq (fun x : ℝ => Real.exp (l * x))]
    rw [cfc_comp_const_mul (r := l) (f := Real.exp) (a := A)
      (ha := (show IsSelfAdjoint A from hA))]
    exact CFC.real_exp_eq_normedSpace_exp (a := l • A)
      (ha := (show IsSelfAdjoint (l • A) from
        hA.smul (by rw [isSelfAdjoint_iff]; simp)))
  have hright :
      hA.cfc (fun x : ℝ => 1 + l * x + g * x ^ 2) =
        1 + l • A + g • A ^ 2 := by
    rw [← hA.cfc_eq (fun x : ℝ => 1 + l * x + g * x ^ 2)]
    rw [cfc_add (a := A) (f := fun x : ℝ => 1 + l * x) (g := fun x : ℝ => g * x ^ 2)]
    · rw [cfc_const_add (1 : ℝ) (fun x : ℝ => l * x) A
        (ha := (show IsSelfAdjoint A from hA))]
      rw [cfc_const_mul_id (r := l) (a := A) (ha := (show IsSelfAdjoint A from hA))]
      rw [cfc_const_mul (r := g) (f := fun x : ℝ => x ^ 2) (a := A)]
      rw [cfc_pow_id (R := ℝ) A 2 (ha := (show IsSelfAdjoint A from hA))]
      simp [pow_two]
  simpa [hleft, hright] using hcfc
end RMT
