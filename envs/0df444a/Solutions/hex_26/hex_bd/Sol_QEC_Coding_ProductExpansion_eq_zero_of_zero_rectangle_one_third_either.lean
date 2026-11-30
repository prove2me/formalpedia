-- Prove2me | solution 1 for QEC.Coding.ProductExpansion.eq_zero_of_zero_rectangle_one_third_either
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T11:06:13.506413+00:00
-- url     : https://prove2.me/submissions/8bbd721c-8bbf-4030-b1a4-dac7f8d68299

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Definitions.hex_37.hex_62.Def_QEC_Coding_ExpanderCodes_ProductExpansion
import Theorems.hex_a0.hex_17.Thm_QEC_Coding_ProductExpansion_HammingWeight_neg
import Theorems.hex_c4.hex_9e.Thm_QEC_Coding_ProductExpansion_row_transpose
import Theorems.hex_55.hex_8e.Thm_QEC_Coding_ProductExpansion_column_transpose
import Theorems.hex_56.hex_72.Thm_QEC_Coding_ProductExpansion_productKernel_transpose_iff
import Theorems.hex_b8.hex_dd.Thm_QEC_Coding_ProductExpansion_isDeltaMinimal_transpose_iff
import Theorems.hex_30.hex_ac.Thm_QEC_Coding_ProductExpansion_eq_zero_of_zero_rectangle_one_third
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator


attribute [local simp] QEC.Coding.ProductExpansion.HammingWeight_neg
attribute [local simp] QEC.Coding.ProductExpansion.row_transpose
attribute [local simp] QEC.Coding.ProductExpansion.column_transpose

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ProductExpansion
universe u v
variable {F : Type u} {W R R' : Type v}
variable [Field F] [Fintype F] [DecidableEq F]
variable [Fintype W] [Fintype R] [Fintype R']
omit [Fintype R] [Fintype R']
namespace QEC.Coding.ProductExpansion
theorem _root_.solution
    (h : Matrix R W F) (h' : Matrix R' W F) (d : Nat)
    (hPositive : 0 < d) (hLength : d ≤ Fintype.card W)
    (hDistance : ∀ c : Word F W, c ∈ (parityCheckCode h).carrier →
      c ≠ 0 → d ≤ HammingWeight c)
    (hDistance' : ∀ c : Word F W, c ∈ (parityCheckCode h').carrier →
      c ≠ 0 → d ≤ HammingWeight c)
    (A B : Finset W)
    (hSizeA : (Fintype.card W : ℝ) - A.card < (d : ℝ) / 3)
    (hSizeB : Fintype.card W - d < B.card)
    (x : Matrix W W F) (hx : ProductKernel h h' x)
    (hMinimal : IsDeltaMinimal h h' ((d : ℝ) / 3) x)
    (hRectangle : (∀ i ∈ B, ∀ j ∈ A, x i j = 0) ∨
      (∀ i ∈ A, ∀ j ∈ B, x i j = 0)) :
    x = 0 := by
  rcases hRectangle with hFirst | hSecond
  · exact eq_zero_of_zero_rectangle_one_third h h' d hPositive hLength
      hDistance hDistance' A B hSizeA hSizeB x hx hMinimal hFirst
  · have hTransposeKernel : ProductKernel h' h x.transpose :=
      (productKernel_transpose_iff h h' x).mp hx
    have hTransposeMinimal : IsDeltaMinimal h' h ((d : ℝ) / 3) x.transpose :=
      (isDeltaMinimal_transpose_iff h' h ((d : ℝ) / 3) x).mpr hMinimal
    have hTransposeRectangle :
        ∀ i ∈ B, ∀ j ∈ A, x.transpose i j = 0 := by
      intro i hi j hj
      exact hSecond j hj i hi
    have hTransposeZero :=
      eq_zero_of_zero_rectangle_one_third h' h d hPositive hLength
        hDistance' hDistance A B hSizeA hSizeB
        x.transpose hTransposeKernel hTransposeMinimal hTransposeRectangle
    have hOriginal := congrArg Matrix.transpose hTransposeZero
    simpa using hOriginal
end QEC.Coding.ProductExpansion
