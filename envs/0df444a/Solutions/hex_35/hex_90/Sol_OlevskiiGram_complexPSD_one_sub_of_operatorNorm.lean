-- Prove2me | solution 1 for OlevskiiGram.complexPSD_one_sub_of_operatorNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:14:15.528226+00:00
-- url     : https://prove2.me/submissions/62160296-e3ac-4aab-9bb2-2c8128e40958

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
import Theorems.hex_02.hex_b4.Thm_OlevskiiGram_complexQuadraticFormRe_eq_operator_inner
import Theorems.hex_f1.hex_d7.Thm_OlevskiiGram_matrixL2Operator_one_sub_apply

set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    matrixL2OperatorNormLE A 1 → ComplexPSD (1 - A) := by
  intro hA x
  rw [complexQuadraticFormRe_eq_operator_inner]
  rw [matrixL2Operator_one_sub_apply]
  let v : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 x
  let T := matrixL2Operator A
  have hinner : Complex.re (inner ℂ v (T v)) ≤ ‖v‖ * ‖T v‖ := by
    exact re_inner_le_norm (𝕜 := ℂ) v (T v)
  have happly : ‖T v‖ ≤ ‖v‖ := by
    simpa using T.le_of_opNorm_le hA v
  have hbound : Complex.re (inner ℂ v (T v)) ≤ ‖v‖ ^ 2 := by
    calc
      Complex.re (inner ℂ v (T v)) ≤ ‖v‖ * ‖T v‖ := hinner
      _ ≤ ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_left happly (norm_nonneg v)
      _ = ‖v‖ ^ 2 := by ring
  have hnonneg : 0 ≤ ‖v‖ ^ 2 - Complex.re (inner ℂ v (T v)) := sub_nonneg.mpr hbound
  convert hnonneg using 1
  simp [v, T, inner_self_eq_norm_sq_to_K, Complex.sub_re, sq]
end OlevskiiGram
