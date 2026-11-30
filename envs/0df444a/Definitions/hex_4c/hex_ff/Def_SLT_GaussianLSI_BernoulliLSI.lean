-- Prove2me | Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
-- name    : SLT_GaussianLSI_BernoulliLSI
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:15:28.00613+00:00
-- url     : https://prove2.me/theorems/4cff0ec8-a564-5466-b1eb-b54b44fd120d
-- title:
--   Bernoulli LSI
-- statement:
--   Definitions and structural lemmas for Bernoulli LSI, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace BernoulliLSI
def signValue (b : Bool) : ℝ := if b then 1 else -1
@[simp] theorem signValue_true : signValue true = 1 := rfl
@[simp] theorem signValue_false : signValue false = -1 := rfl
@[simp] theorem signValue_sq (b : Bool) : (signValue b)^2 = 1 := by
  cases b <;> simp [signValue]
@[simp] theorem signValue_not (b : Bool) : signValue (!b) = -signValue b := by
  cases b <;> simp [signValue]
variable {n : ℕ}
def flipCoord (j : Fin n) (ε : Fin n → Bool) : Fin n → Bool :=
  update ε j (!ε j)
@[simp] theorem flipCoord_same (j : Fin n) (ε : Fin n → Bool) :
    (flipCoord j ε) j = !ε j := by
  simp [flipCoord]
def bernoulliUniform (n : ℕ) : Measure (Fin n → Bool) :=
  ((Finset.univ : Finset (Fin n → Bool)).card : ℝ≥0∞)⁻¹ • Measure.count
instance (n : ℕ) : IsProbabilityMeasure (bernoulliUniform n) := by
  constructor
  unfold bernoulliUniform
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Measure.count_apply_finite Set.univ Set.finite_univ]
  simp only [Set.Finite.toFinset_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [ENNReal.inv_mul_cancel]
  · -- 2^n ≠ 0
    apply pow_ne_zero
    norm_num
  · -- 2^n ≠ ⊤
    exact ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
def gradientNormSq (n : ℕ) (h : (Fin n → Bool) → ℝ) (ε : Fin n → Bool) : ℝ :=
  ∑ j : Fin n, (h ε - h (flipCoord j ε))^2
def twoPointEntropyCoord {n : ℕ} (j : Fin n) (h : (Fin n → Bool) → ℝ)
    (ε : Fin n → Bool) : ℝ :=
  let a := (h ε)^2
  let b := (h (flipCoord j ε))^2
  (a * log a + b * log b) / 2 - (a + b) / 2 * log ((a + b) / 2)
def totalTwoPointEntropy {n : ℕ} (h : (Fin n → Bool) → ℝ) (ε : Fin n → Bool) : ℝ :=
  ∑ j : Fin n, twoPointEntropyCoord j h ε
def condMeanLast {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) (ε' : Fin n → Bool) : ℝ :=
  (f (Fin.snoc ε' true) + f (Fin.snoc ε' false)) / 2
def twoPointEntropyLast {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) (ε' : Fin n → Bool) : ℝ :=
  let a := f (Fin.snoc ε' true)
  let b := f (Fin.snoc ε' false)
  (a * log a + b * log b) / 2 - (a + b) / 2 * log ((a + b) / 2)
def twoPointEnt (a b : ℝ) : ℝ :=
  (a * log a + b * log b) / 2 - (a + b) / 2 * log ((a + b) / 2)
def jensenGap (x y : ℝ) : ℝ :=
  (x * log x + y * log y) / 2 - (x + y) / 2 * log ((x + y) / 2)
def binaryKLfromUniform (p : ℝ) : ℝ := Real.log 2 - Real.binEntropy p
def sliceTrue {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun ε' => h (Fin.snoc ε' true)
def sliceFalse {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun ε' => h (Fin.snoc ε' false)
def condMeanSqrt {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun ε' => sqrt ((h (Fin.snoc ε' true))^2 + (h (Fin.snoc ε' false))^2) / sqrt 2
open EfronSteinApp GaussianPoincare
def toRademacher {n : ℕ} (ε : Fin n → Bool) : RademacherSpace n :=
  fun i => signValue (ε i)
def fromRademacher {n : ℕ} (x : RademacherSpace n)
    (_hx : ∀ i, x i = 1 ∨ x i = -1) : Fin n → Bool :=
  fun i => (x i = 1)
end BernoulliLSI
end


