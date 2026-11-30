-- Prove2me | solution 1 for GrothendieckBessel.FiniteHermitianPositiveContraction.toComplexLoewner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:10:44.632339+00:00
-- url     : https://prove2.me/submissions/3243376f-bf13-44b3-b5ba-416ce9826671

import Definitions.hex_f9.hex_b1.Def_Lean_Code_Conventions
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
import Definitions.hex_d9.hex_cc.Def_Lean_Code_StepFunctions
import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last


section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
namespace GrothendieckBessel
private theorem complexQuadraticFormRe_eq_kernelSum
    {F : Type*} [Fintype F]
    (h : F → F → ℂ) (x : F → ℂ) :
    OlevskiiGram.complexQuadraticFormRe h x =
      (∑ j, ∑ k, star (x j) * star (star (x k)) * h j k).re := by
  unfold OlevskiiGram.complexQuadraticFormRe
  apply congrArg Complex.re
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  apply Finset.sum_congr rfl
  intro k _hk
  simp only [star_star]
  ring
private theorem complexQuadraticFormRe_one
    {F : Type*} [Fintype F] [DecidableEq F]
    (x : F → ℂ) :
    OlevskiiGram.complexQuadraticFormRe (1 : Matrix F F ℂ) x =
      ∑ j, ‖x j‖ ^ 2 := by
  have hq := complexQuadraticFormRe_eq_kernelSum (fun j k => (1 : Matrix F F ℂ) j k) x
  rw [show OlevskiiGram.complexQuadraticFormRe (1 : Matrix F F ℂ) x =
    OlevskiiGram.complexQuadraticFormRe (fun j k => (1 : Matrix F F ℂ) j k) x from rfl, hq]
  simp [Matrix.one_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
  apply Finset.sum_congr rfl
  intro j _hj
  norm_cast
private theorem complexQuadraticFormRe_sub
    {F : Type*} [Fintype F]
    (A B : Matrix F F ℂ) (x : F → ℂ) :
    OlevskiiGram.complexQuadraticFormRe (A - B) x =
      OlevskiiGram.complexQuadraticFormRe A x -
        OlevskiiGram.complexQuadraticFormRe B x := by
  unfold OlevskiiGram.complexQuadraticFormRe
  rw [← Complex.sub_re]
  apply congrArg Complex.re
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
end GrothendieckBessel
end
end

set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
open GrothendieckBessel
namespace GrothendieckBessel
namespace FiniteHermitianPositiveContraction
theorem _root_.solution
    {F : Type*} [Fintype F] [DecidableEq F]
    {h : F → F → ℂ} (hh : FiniteHermitianPositiveContraction h) :
    OlevskiiGram.ComplexLoewnerBetweenZeroAndOne h := by
  constructor
  · intro x
    have hq := (hh.2 Finset.univ (fun j => star (x j))).1
    rw [complexQuadraticFormRe_eq_kernelSum h x]
    simpa [mul_assoc] using hq
  · intro x
    have hq := (hh.2 Finset.univ (fun j => star (x j))).2
    have hupper :
        OlevskiiGram.complexQuadraticFormRe h x ≤ ∑ j, ‖x j‖ ^ 2 := by
      rw [complexQuadraticFormRe_eq_kernelSum h x]
      simpa [mul_assoc] using hq
    let hm : Matrix F F ℂ := Matrix.of h
    change 0 ≤ OlevskiiGram.complexQuadraticFormRe ((1 : Matrix F F ℂ) - hm) x
    rw [complexQuadraticFormRe_sub, complexQuadraticFormRe_one]
    exact sub_nonneg.mpr hupper
end FiniteHermitianPositiveContraction
end GrothendieckBessel
