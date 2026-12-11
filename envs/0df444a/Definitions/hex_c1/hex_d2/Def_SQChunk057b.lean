-- Prove2me | Definitions.hex_c1.hex_d2.Def_SQChunk057b
-- name    : SQChunk057b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:35:01.202684+00:00
-- url     : https://prove2.me/theorems/c1d22d19-6129-5625-a6ac-4c7568e36937
-- title:
--   SQChunk057b
-- statement:
--   SQChunk057b is a continuation chunk in the square-exponent matrix development, following the published chunk 056b. It continues the construction of directed bundles and padded matrices with the same statements and proofs as the staged 057b development, importing the published 056b predecessor.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/057b/chunk_57b.lean (gate run188).

import Definitions.hex_5d.hex_3c.Def_SQChunk056b
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Character.ChargedSeparation -/

open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

/-!
# The charged separation inequality for actual characters

The output is evaluated using full direct-sum additivity.  Exactly `6*M`
source copies are paid for, and the auxiliary dot product is retained.  In
the equal-value case the number of output blocks cancels the factor `M` in
that source cost, but never the auxiliary dot-product factor.
-/

noncomputable section

open scoped BigOperators NNReal
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass

theorem Character.charged_separation (f : Character)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {M : ℕ} (hM : 0 < M) (A : Fin M → Tensor O X Y Z) :
    (∑ h, f (ofTensor (A h))) *
        f (ofTensor (Separation.dotPairingX (Fin M))) ≤
      (6 * M : ℝ≥0) * f (ofTensor (Separation.shared A)) := by
  obtain ⟨P, hconstant, hdegree, heval⟩ := Separation.finite_charged_separation hM A
  have h := f.polynomial_constant_le
    (Tensor.directSum (fun _ : Fin (6 * M) => Separation.shared A))
    (Separation.separated A) P ((M - 1) ^ 2) hconstant hdegree heval
  rw [Character.map_directSum_const] at h
  have houtput : f (ofTensor (Separation.separated A)) =
      (∑ h, f (ofTensor (A h))) *
        f (ofTensor (Separation.dotPairingX (Fin M))) := by
    unfold Separation.separated
    rw [Character.map_directSum_fin]
    simp only [← ofTensor_mul, Character.map_mul, Finset.sum_mul]
  rw [houtput] at h
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

/-- The block count pays the growing part of the separation cost.  The
remaining factor six is fixed, and is removed only in a later power limit. -/
theorem Character.charged_separation_equal (f : Character)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {M : ℕ} (hM : 0 < M) (A : Fin M → Tensor O X Y Z)
    (c : ℝ≥0) (hvalue : ∀ h, f (ofTensor (A h)) = c) :
    c * f (ofTensor (Separation.dotPairingX (Fin M))) ≤
      6 * f (ofTensor (Separation.shared A)) := by
  have h := f.charged_separation hM A
  simp only [hvalue, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have hM' : (0 : ℝ≥0) < M := by exact_mod_cast hM
  apply (mul_le_mul_iff_right₀ hM').mp
  calc
    (M : ℝ≥0) * (c * f (ofTensor (Separation.dotPairingX (Fin M)))) =
        ((M : ℝ≥0) * c) * f (ofTensor (Separation.dotPairingX (Fin M))) :=
      (mul_assoc _ _ _).symm
    _ ≤ (6 * M : ℝ≥0) * f (ofTensor (Separation.shared A)) := h
    _ = (M : ℝ≥0) * (6 * f (ofTensor (Separation.shared A))) := by ring

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TagHeterogeneous -/

open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

/-!
# Heterogeneous shared-first-leg tensors

Padding a branch adds only zero coordinates. The extra uniform labels used by
the separation construction are removed by actual independent local maps.
The first leg is shared throughout; no direct-sum additivity is used here.
-/

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TagHeterogeneous

variable {X Y Z Y₀ Z₀ Y₁ Z₁ Y₂ Z₂ : Type*}

/-- Two heterogeneous branches with one common first coordinate. -/
def sharedTwo (T : Tensor O X Y₀ Z₀) (S : Tensor O X Y₁ Z₁) :
    Tensor O X (Y₀ ⊕ Y₁) (Z₀ ⊕ Z₁)
  | x, .inl y, .inl z => T x y z
  | x, .inr y, .inr z => S x y z
  | _, _, _ => 0

/-- Zero extension into the left summand on the last two legs. -/
def padLeft (T : Tensor O X Y₀ Z₀) : Tensor O X (Y₀ ⊕ Y₁) (Z₀ ⊕ Z₁)
  | x, .inl y, .inl z => T x y z
  | _, _, _ => 0

/-- Zero extension into the right summand on the last two legs. -/
def padRight (T : Tensor O X Y₁ Z₁) : Tensor O X (Y₀ ⊕ Y₁) (Z₀ ⊕ Z₁)
  | x, .inr y, .inr z => T x y z
  | _, _, _ => 0

section Padding

variable [Fintype X] [Fintype Y₀] [Fintype Z₀]
variable [Fintype Y₁] [Fintype Z₁]

/-- Zero padding is an equivalence under mutual actual restriction. -/
theorem ofTensor_padLeft (T : Tensor O X Y₀ Z₀) :
    TensorClass.ofTensor (padLeft (Y₁ := Y₁) (Z₁ := Z₁) T) =
      TensorClass.ofTensor T := by
  classical
  apply TensorClass.ofTensor_eq
  · have h := CoefficientTensor.Restricts.pullback
      (padLeft (Y₁ := Y₁) (Z₁ := Z₁) T) id Sum.inl Sum.inl
    exact h
  · refine ⟨(fun x i => if i = x then 1 else 0),
      (fun y j => match y with
        | .inl v => if j = v then 1 else 0
        | .inr _ => 0),
      (fun z k => match z with
        | .inl v => if k = v then 1 else 0
        | .inr _ => 0), ?_⟩
    funext x y z
    cases y <;> cases z <;>
      simp [padLeft, Tensor.restrict, ite_mul, mul_ite]

/-- Right zero padding also has explicit inclusion and projection maps. -/
theorem ofTensor_padRight (T : Tensor O X Y₁ Z₁) :
    TensorClass.ofTensor (padRight (Y₀ := Y₀) (Z₀ := Z₀) T) =
      TensorClass.ofTensor T := by
  classical
  apply TensorClass.ofTensor_eq
  · have h := CoefficientTensor.Restricts.pullback
      (padRight (Y₀ := Y₀) (Z₀ := Z₀) T) id Sum.inr Sum.inr
    exact h
  · refine ⟨(fun x i => if i = x then 1 else 0),
      (fun y j => match y with
        | .inl _ => 0
        | .inr v => if j = v then 1 else 0),
      (fun z k => match z with
        | .inl _ => 0
        | .inr v => if k = v then 1 else 0), ?_⟩
    funext x y z
    cases y <;> cases z <;>
      simp [padRight, Tensor.restrict, ite_mul, mul_ite]

end Padding

/-- Keep just one matched pair of sectors in a common ambient tensor. -/
def maskedFamily {M : ℕ} (ly : Y → Fin M) (lz : Z → Fin M)
    (T : Tensor O X Y Z) (h : Fin M) : Tensor O X Y Z :=
  fun x y z => if ly y = h ∧ lz z = h then T x y z else 0

section Labels

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Redundant labels are removed by selecting each coordinate's own sector;
the reverse maps are the corresponding zero extensions. -/
theorem ofTensor_shared_maskedFamily {M : ℕ}
    (ly : Y → Fin M) (lz : Z → Fin M) (T : Tensor O X Y Z)
    (hcross : ∀ x y z, ly y ≠ lz z → T x y z = 0) :
    TensorClass.ofTensor (Separation.shared (maskedFamily ly lz T)) =
      TensorClass.ofTensor T := by
  classical
  apply TensorClass.ofTensor_eq
  · have hp : Tensor.pullback id (fun y => (ly y, y)) (fun z => (lz z, z))
        (Separation.shared (maskedFamily ly lz T)) = T := by
      funext x y z
      by_cases h : ly y = lz z
      · simp [Tensor.pullback, Separation.shared, maskedFamily, h]
      · simp [Tensor.pullback, Separation.shared, h, hcross x y z h]
    simpa only [hp] using
      (CoefficientTensor.Restricts.pullback (Separation.shared (maskedFamily ly lz T))
        id (fun y => (ly y, y)) (fun z => (lz z, z)))
  · refine ⟨(fun x i => if i = x then 1 else 0),
      (fun y j => if j = y.2 then if ly y.2 = y.1 then 1 else 0 else 0),
      (fun z k => if k = z.2 then if lz z.2 = z.1 then 1 else 0 else 0), ?_⟩
    funext x y z
    by_cases h : y.1 = z.1
    · simp [Tensor.restrict, Separation.shared, maskedFamily, h,
        ite_mul, mul_ite]
      split_ifs <;> simp_all
    · by_cases hy : ly y.2 = y.1
      · by_cases hz : lz z.2 = z.1
        · have hc : T x y.2 z.2 = 0 := hcross _ _ _ (by simpa [hy, hz] using h)
          simp [Tensor.restrict, Separation.shared, h, hy, hz,
            hc, ite_mul, mul_ite]
        · simp [Tensor.restrict, Separation.shared, h, hy, hz,
            mul_ite]
      · simp [Tensor.restrict, Separation.shared, h, hy,
          mul_ite]

end Labels

/-- A two-sector label independent of the coordinate inside the sector. -/
def twoLabel : Y₀ ⊕ Y₁ → Fin 2
  | .inl _ => 0
  | .inr _ => 1

/-- Both branches now use the same ambient last two legs. -/
def twoFamily (T : Tensor O X Y₀ Z₀) (S : Tensor O X Y₁ Z₁) :
    Fin 2 → Tensor O X (Y₀ ⊕ Y₁) (Z₀ ⊕ Z₁) :=
  ![padLeft T, padRight S]

theorem twoFamily_eq_maskedFamily
    (T : Tensor O X Y₀ Z₀) (S : Tensor O X Y₁ Z₁) :
    twoFamily T S = maskedFamily twoLabel twoLabel (sharedTwo T S) := by
  funext h x y z
  fin_cases h <;> cases y <;> cases z <;>
    simp [twoFamily, maskedFamily, twoLabel, sharedTwo, padLeft, padRight]

theorem ofTensor_shared_twoFamily
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype Y₁] [Fintype Z₁]
    (T : Tensor O X Y₀ Z₀) (S : Tensor O X Y₁ Z₁) :
    TensorClass.ofTensor (Separation.shared (twoFamily T S)) =
      TensorClass.ofTensor (sharedTwo T S) := by
  rw [twoFamily_eq_maskedFamily]
  apply ofTensor_shared_maskedFamily
  intro x y z h
  cases y <;> cases z <;> simp_all [sharedTwo, twoLabel]

theorem ofTensor_twoFamily
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype Y₁] [Fintype Z₁]
    (T : Tensor O X Y₀ Z₀) (S : Tensor O X Y₁ Z₁) (h : Fin 2) :
    TensorClass.ofTensor (twoFamily T S h) =
      ![TensorClass.ofTensor T, TensorClass.ofTensor S] h := by
  fin_cases h <;> simp [twoFamily, ofTensor_padLeft, ofTensor_padRight]

/-- Three heterogeneous branches, still sharing one first leg. -/
def sharedThree (T : Tensor O X Y₀ Z₀) (S : Tensor O X Y₁ Z₁)
    (U : Tensor O X Y₂ Z₂) :
    Tensor O X (Y₀ ⊕ (Y₁ ⊕ Y₂)) (Z₀ ⊕ (Z₁ ⊕ Z₂)) :=
  sharedTwo T (sharedTwo S U)

def threeLabel : Y₀ ⊕ (Y₁ ⊕ Y₂) → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- The three padded branches used by the uniform tag theorem. -/
def threeFamily (T : Tensor O X Y₀ Z₀) (S : Tensor O X Y₁ Z₁)
    (U : Tensor O X Y₂ Z₂) :
    Fin 3 → Tensor O X (Y₀ ⊕ (Y₁ ⊕ Y₂)) (Z₀ ⊕ (Z₁ ⊕ Z₂)) :=
  ![padLeft T, padRight (padLeft S), padRight (padRight U)]

theorem threeFamily_eq_maskedFamily
    (T : Tensor O X Y₀ Z₀) (S : Tensor O X Y₁ Z₁)
    (U : Tensor O X Y₂ Z₂) :
    threeFamily T S U = maskedFamily threeLabel threeLabel (sharedThree T S U) := by
  funext h x y z
  fin_cases h <;> rcases y with y | (y | y) <;> rcases z with z | (z | z) <;>
    simp [threeFamily, maskedFamily, threeLabel, sharedThree, sharedTwo, padLeft, padRight]

theorem ofTensor_shared_threeFamily
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype Y₁] [Fintype Z₁]
    [Fintype Y₂] [Fintype Z₂]
    (T : Tensor O X Y₀ Z₀) (S : Tensor O X Y₁ Z₁)
    (U : Tensor O X Y₂ Z₂) :
    TensorClass.ofTensor (Separation.shared (threeFamily T S U)) =
      TensorClass.ofTensor (sharedThree T S U) := by
  rw [threeFamily_eq_maskedFamily]
  apply ofTensor_shared_maskedFamily
  intro x y z h
  rcases y with y | (y | y) <;> rcases z with z | (z | z) <;>
    simp_all [sharedThree, sharedTwo, threeLabel]

theorem ofTensor_threeFamily
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype Y₁] [Fintype Z₁]
    [Fintype Y₂] [Fintype Z₂]
    (T : Tensor O X Y₀ Z₀) (S : Tensor O X Y₁ Z₁)
    (U : Tensor O X Y₂ Z₂) (h : Fin 3) :
    TensorClass.ofTensor (threeFamily T S U h) =
      ![TensorClass.ofTensor T, TensorClass.ofTensor S, TensorClass.ofTensor U] h := by
  fin_cases h <;> simp [threeFamily, ofTensor_padLeft, ofTensor_padRight]

/-- The middle polynomial branch keeps its original first-leg reversal. -/
def triplingMiddleTensor (a h : ℕ) :
    Tensor O (Fin a) (Fin (a + h - 1)) (Fin h) :=
  fun x k j => polynomialTensor a h (triplingReverse x) j k

/-- The actual polynomial sector assembly is exactly a heterogeneous shared
tensor; in particular all six mismatched sector blocks remain zero. -/
theorem triplingSectorTensor_eq_sharedThree (a h : ℕ) :
    triplingSectorTensor a h = sharedThree (polynomialTensor a h)
      (triplingMiddleTensor a h) (polynomialTensor a h) := by
  funext x y z
  rcases y with y | (y | y) <;> rcases z with z | (z | z) <;> rfl

/-- This is the exact uniform-tag input representing the three-sector
polynomial degeneration, with a literal common first-input space. -/
theorem ofTensor_tripling_uniform (a h : ℕ) :
    TensorClass.ofTensor (Separation.shared
      (threeFamily (polynomialTensor a h) (triplingMiddleTensor a h)
        (polynomialTensor a h))) = TensorClass.ofTensor (triplingSectorTensor a h) := by
  rw [ofTensor_shared_threeFamily, triplingSectorTensor_eq_sharedThree]

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TagHeterogeneous

/-! unit 2: OAI.LinearAlgebra.TensorSpectrum.TagEntropy -/

/-!
# The finite weighted entropy inequality

The positive-parameter inequality is the weighted arithmetic--geometric mean
inequality applied to `c i ^ (1 / p) / q i`. Zero weights contribute the factor
one, and are treated before taking logarithms. The logarithmic AM--GM argument
below uses only `Real.log_le_sub_one_of_pos`.

The zero-parameter endpoint has a separate pointwise hypothesis: if every
`c i ≤ x`, then the weighted product is at most `x`.
-/

namespace OAI.LinearAlgebra.TensorSpectrum

open scoped BigOperators

private theorem fin_nonempty_of_probability_sum {s : ℕ} (q : Fin s → ℝ)
    (hqsum : ∑ i, q i = 1) : Nonempty (Fin s) := by
  cases s with
  | zero => simp at hqsum
  | succ s => exact ⟨0⟩

/-- The logarithmic weighted AM--GM inequality, with an upper bound on the
weighted arithmetic mean. The weights may vanish. -/
theorem weighted_log_le_log_of_sum_le {s : ℕ}
    (q a : Fin s → ℝ) (B : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1)
    (ha : ∀ i, 0 < a i) (hB : 0 < B)
    (hmean : ∑ i, q i * a i ≤ B) :
    ∑ i, q i * Real.log (a i) ≤ Real.log B := by
  have hterm (i : Fin s) :
      q i * (Real.log (a i) - Real.log B) ≤ q i * (a i / B - 1) := by
    simpa only [Real.log_div (ha i).ne' hB.ne'] using
      mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (ha i) hB)) (hq i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin s))) =>
    hterm i)
  have hsum' :
      (∑ i, q i * Real.log (a i)) - Real.log B ≤
        (∑ i, q i * a i) / B - 1 := by
    simpa only [mul_sub, ← mul_div_assoc, mul_one, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hqsum, one_mul, ← Finset.sum_div] using hsum
  have hdiv : (∑ i, q i * a i) / B ≤ 1 :=
    (div_le_iff₀ hB).2 (by simpa only [one_mul] using hmean)
  linarith

/-- A product form of weighted AM--GM, proved from its logarithmic form. -/
theorem weighted_geometric_mean_le_of_sum_le {s : ℕ}
    (q a : Fin s → ℝ) (B : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1)
    (ha : ∀ i, 0 < a i) (hB : 0 < B)
    (hmean : ∑ i, q i * a i ≤ B) :
    ∏ i, (a i) ^ (q i) ≤ B := by
  apply (Real.log_le_log_iff
    (Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (ha i) (q i))) hB).1
  calc
    Real.log (∏ i, (a i) ^ (q i)) = ∑ i, q i * Real.log (a i) := by
      rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (ha i) (q i)).ne')]
      exact Finset.sum_congr rfl (fun i _ => Real.log_rpow (ha i) (q i))
    _ ≤ Real.log B := weighted_log_le_log_of_sum_le q a B hq hqsum ha hB hmean

/-- The finite entropy/tag inequality for a positive real parameter.
The convention `x ^ (0 : ℝ) = 1` includes every zero weight. -/
theorem tag_entropy_product_le {s : ℕ}
    (p : ℝ) (c q : Fin s → ℝ)
    (hp : 0 < p) (hc : ∀ i, 0 < c i)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1) :
    (∏ i, (c i / (q i) ^ p) ^ (q i)) ≤
      (∑ i, (c i) ^ (1 / p)) ^ p := by
  classical
  let a : Fin s → ℝ := fun i => if q i = 0 then 1 else (c i) ^ (1 / p) / q i
  let B : ℝ := ∑ i, (c i) ^ (1 / p)
  have ha : ∀ i, 0 < a i := by
    intro i
    by_cases hi : q i = 0
    · simp [a, hi]
    · have hqi : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hi)
      simpa only [a, if_neg hi] using
        div_pos (Real.rpow_pos_of_pos (hc i) (1 / p)) hqi
  have : Nonempty (Fin s) := fin_nonempty_of_probability_sum q hqsum
  have hB : 0 < B :=
    Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hc i) (1 / p))
      Finset.univ_nonempty
  have hmean : ∑ i, q i * a i ≤ B := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : q i = 0
    · simpa only [hi, zero_mul] using (Real.rpow_pos_of_pos (hc i) (1 / p)).le
    · have hcancel : q i * a i = (c i) ^ (1 / p) := by
        simp only [a, if_neg hi]
        field_simp [hi]
      exact hcancel.le
  have hlog := weighted_log_le_log_of_sum_le q a B hq hqsum ha hB hmean
  have hfactor_pos (i : Fin s) : 0 < (c i / (q i) ^ p) ^ (q i) := by
    by_cases hi : q i = 0
    · simp only [hi, Real.rpow_zero, zero_lt_one]
    · have hqi : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hi)
      exact Real.rpow_pos_of_pos
        (div_pos (hc i) (Real.rpow_pos_of_pos hqi p)) (q i)
  have hfactor_log (i : Fin s) :
      Real.log ((c i / (q i) ^ p) ^ (q i)) = p * (q i * Real.log (a i)) := by
    by_cases hi : q i = 0
    · simp [hi]
    · have hqi : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hi)
      rw [Real.log_rpow (div_pos (hc i) (Real.rpow_pos_of_pos hqi p)),
        Real.log_div (hc i).ne' (Real.rpow_pos_of_pos hqi p).ne',
        Real.log_rpow hqi p]
      simp only [a, if_neg hi]
      rw [Real.log_div (Real.rpow_pos_of_pos (hc i) (1 / p)).ne' hqi.ne',
        Real.log_rpow (hc i) (1 / p)]
      field_simp [hp.ne']
  apply (Real.log_le_log_iff
    (Finset.prod_pos (fun i _ => hfactor_pos i)) (Real.rpow_pos_of_pos hB p)).1
  change Real.log (∏ i, (c i / (q i) ^ p) ^ (q i)) ≤ Real.log (B ^ p)
  rw [Real.log_prod (fun i _ => (hfactor_pos i).ne'), Real.log_rpow hB p]
  calc
    (∑ i, Real.log ((c i / (q i) ^ p) ^ (q i))) =
        p * (∑ i, q i * Real.log (a i)) := by
      simp_rw [hfactor_log]
      exact (Finset.mul_sum _ _ _).symm
    _ ≤ p * Real.log B := mul_le_mul_of_nonneg_left hlog hp.le

/-- Compose the entropy inequality with a bound on the optimized power sum. -/
theorem tag_entropy_product_le_of_bound {s : ℕ}
    (p x : ℝ) (c q : Fin s → ℝ)
    (hp : 0 < p) (hc : ∀ i, 0 < c i)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1)
    (hbound : (∑ i, (c i) ^ (1 / p)) ^ p ≤ x) :
    (∏ i, (c i / (q i) ^ p) ^ (q i)) ≤ x :=
  (tag_entropy_product_le p c q hp hc hq hqsum).trans hbound

/-- A weighted product of positive numbers is bounded by any pointwise upper
bound. This is the endpoint needed when the tag parameter is zero. -/
theorem weighted_geometric_mean_le_of_pointwise {s : ℕ}
    (c q : Fin s → ℝ) (x : ℝ)
    (hc : ∀ i, 0 < c i) (hq : ∀ i, 0 ≤ q i)
    (hqsum : ∑ i, q i = 1) (hcx : ∀ i, c i ≤ x) :
    (∏ i, (c i) ^ (q i)) ≤ x := by
  have : Nonempty (Fin s) := fin_nonempty_of_probability_sum q hqsum
  obtain ⟨i⟩ := ‹Nonempty (Fin s)›
  have hx : 0 < x := (hc i).trans_le (hcx i)
  apply weighted_geometric_mean_le_of_sum_le q c x hq hqsum hc hx
  calc
    (∑ i, q i * c i) ≤ ∑ i, q i * x :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hcx i) (hq i))
    _ = x := by rw [← Finset.sum_mul, hqsum, one_mul]

/-- The zero-parameter tag inequality, in the same product notation as the
positive-parameter result. No limiting convention for `1 / p` is used. -/
theorem tag_entropy_product_zero_le {s : ℕ}
    (c q : Fin s → ℝ) (x : ℝ)
    (hc : ∀ i, 0 < c i) (hq : ∀ i, 0 ≤ q i)
    (hqsum : ∑ i, q i = 1) (hcx : ∀ i, c i ≤ x) :
    (∏ i, (c i / (q i) ^ (0 : ℝ)) ^ (q i)) ≤ x := by
  simpa only [Real.rpow_zero, div_one] using
    weighted_geometric_mean_le_of_pointwise c q x hc hq hqsum hcx

/-- Rewrite the quotient product as the exponential of the Shannon entropy
times the unnormalized weighted product. This identity also holds at `p = 0`
and at zero weights; it requires no normalization of the weights. -/
theorem tag_entropy_product_eq_exp {s : ℕ}
    (p : ℝ) (c q : Fin s → ℝ)
    (hc : ∀ i, 0 < c i) (hq : ∀ i, 0 ≤ q i) :
    (∏ i, (c i / (q i) ^ p) ^ (q i)) =
      Real.exp (p * (-(∑ i, q i * Real.log (q i)))) *
        (∏ i, (c i) ^ (q i)) := by
  have hfactor_pos (i : Fin s) : 0 < (c i / (q i) ^ p) ^ (q i) := by
    by_cases hi : q i = 0
    · simp only [hi, Real.rpow_zero, zero_lt_one]
    · have hqi : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hi)
      exact Real.rpow_pos_of_pos
        (div_pos (hc i) (Real.rpow_pos_of_pos hqi p)) (q i)
  have hfactor_log (i : Fin s) :
      Real.log ((c i / (q i) ^ p) ^ (q i)) =
        q i * Real.log (c i) - p * (q i * Real.log (q i)) := by
    by_cases hi : q i = 0
    · simp [hi]
    · have hqi : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hi)
      rw [Real.log_rpow (div_pos (hc i) (Real.rpow_pos_of_pos hqi p)),
        Real.log_div (hc i).ne' (Real.rpow_pos_of_pos hqi p).ne',
        Real.log_rpow hqi p]
      ring
  have hcprod : 0 < ∏ i, (c i) ^ (q i) :=
    Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (hc i) (q i))
  apply Real.log_injOn_pos (Finset.prod_pos (fun i _ => hfactor_pos i))
    (mul_pos (Real.exp_pos _) hcprod)
  calc
    Real.log (∏ i, (c i / (q i) ^ p) ^ (q i)) =
        ∑ i, (q i * Real.log (c i) - p * (q i * Real.log (q i))) := by
      rw [Real.log_prod (fun i _ => (hfactor_pos i).ne')]
      exact Finset.sum_congr rfl (fun i _ => hfactor_log i)
    _ = p * (-(∑ i, q i * Real.log (q i))) +
        ∑ i, q i * Real.log (c i) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    _ = Real.log (Real.exp (p * (-(∑ i, q i * Real.log (q i)))) *
        (∏ i, (c i) ^ (q i))) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hcprod.ne', Real.log_exp,
        Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hc i) (q i)).ne')]
      congr 1
      exact (Finset.sum_congr rfl (fun i _ => Real.log_rpow (hc i) (q i))).symm

/-- The positive-parameter entropy inequality in exponential notation. -/
theorem tag_entropy_exp_le {s : ℕ}
    (p : ℝ) (c q : Fin s → ℝ)
    (hp : 0 < p) (hc : ∀ i, 0 < c i)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1) :
    Real.exp (p * (-(∑ i, q i * Real.log (q i)))) *
        (∏ i, (c i) ^ (q i)) ≤ (∑ i, (c i) ^ (1 / p)) ^ p := by
  rw [← tag_entropy_product_eq_exp p c q hc hq]
  exact tag_entropy_product_le p c q hp hc hq hqsum

/-- Compose the exponential entropy inequality with an optimized power-sum
bound, without further assumptions on the auxiliary parameter `x`. -/
theorem tag_entropy_exp_le_of_bound {s : ℕ}
    (p x : ℝ) (c q : Fin s → ℝ)
    (hp : 0 < p) (hc : ∀ i, 0 < c i)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1)
    (hbound : (∑ i, (c i) ^ (1 / p)) ^ p ≤ x) :
    Real.exp (p * (-(∑ i, q i * Real.log (q i)))) *
        (∏ i, (c i) ^ (q i)) ≤ x :=
  (tag_entropy_exp_le p c q hp hc hq hqsum).trans hbound

/-- The zero-parameter endpoint in exponential entropy notation. -/
theorem tag_entropy_exp_zero_le {s : ℕ}
    (c q : Fin s → ℝ) (x : ℝ)
    (hc : ∀ i, 0 < c i) (hq : ∀ i, 0 ≤ q i)
    (hqsum : ∑ i, q i = 1) (hcx : ∀ i, c i ≤ x) :
    Real.exp ((0 : ℝ) * (-(∑ i, q i * Real.log (q i)))) *
        (∏ i, (c i) ^ (q i)) ≤ x := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using
    weighted_geometric_mean_le_of_pointwise c q x hc hq hqsum hcx

end OAI.LinearAlgebra.TensorSpectrum

/-! unit 3: OAI.LinearAlgebra.TensorSpectrum.TagGrowth -/

/-!
# Removing polynomial overhead from tensor-power inequalities

A fixed polynomial factor cannot compensate for a strictly smaller exponential
base. The exponent of the overhead may be any fixed nonnegative real number.
This is the scalar limit step used after the finite-word tag decomposition.
-/

namespace OAI.LinearAlgebra.TensorSpectrum

open Filter Asymptotics

/-- Remove a fixed real polynomial overhead from an inequality valid for every
positive tensor power. This statement includes zero exponential bases. -/
theorem le_of_pow_le_polynomial_mul_pow
    (A B C q : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hC : 0 < C) (_hq : 0 ≤ q)
    (h : ∀ N : ℕ, 1 ≤ N →
      B ^ N ≤ C * ((N : ℝ) + 1) ^ q * A ^ N) : B ≤ A := by
  by_contra hnot
  have hAB : A < B := lt_of_not_ge hnot
  have hBpos : 0 < B := hA.trans_lt hAB
  obtain ⟨k, hqk⟩ := exists_nat_ge q
  have hnorm : ‖A‖ < B := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hA] using hAB
  have hsmall : ∀ᶠ N : ℕ in atTop,
      ‖(C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N)‖ ≤
        (1 / 2 : ℝ) * ‖B ^ N‖ :=
    ((isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt k hnorm).const_mul_left
      (C * (2 : ℝ) ^ k)).def (by norm_num)
  obtain ⟨N, hN, hsmallN⟩ := ((eventually_ge_atTop (1 : ℕ)).and hsmall).exists
  have hNreal : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hpoly : ((N : ℝ) + 1) ^ q ≤ (2 : ℝ) ^ k * (N : ℝ) ^ k := by
    calc
      ((N : ℝ) + 1) ^ q ≤ ((N : ℝ) + 1) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hqk
      _ = ((N : ℝ) + 1) ^ k := Real.rpow_natCast _ _
      _ ≤ (2 * (N : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = (2 : ℝ) ^ k * (N : ℝ) ^ k := mul_pow _ _ _
  have hlarge : B ^ N ≤ (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) := by
    calc
      B ^ N ≤ C * ((N : ℝ) + 1) ^ q * A ^ N := h N hN
      _ ≤ C * ((2 : ℝ) ^ k * (N : ℝ) ^ k) * A ^ N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC.le)
          (pow_nonneg hA N)
      _ = (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) := by ring
  have hnonneg : 0 ≤ (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) := by
    positivity
  have hsmall' : (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) ≤
      (1 / 2 : ℝ) * B ^ N := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg,
      abs_of_nonneg (pow_nonneg hBpos.le N)] using hsmallN
  have hBN : 0 < B ^ N := pow_pos hBpos N
  linarith

end OAI.LinearAlgebra.TensorSpectrum

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Prices.Fields -/

/-!
# Normalization after changing the marked sites

Placement preserves products but may lose additivity. Its action on
full diagonals determines an exponent. Taking the inverse power restores
additivity, as the binomial expansion has only linearly many types.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S T : Type} [Field K] [Fintype S] [Fintype T]

theorem ordinary_mono {D E : ℝ} (h : D ≤ E) : ordinary K S D ⊆ ordinary K S E := by
  rintro P ⟨d, ⟨hd, hd'⟩, f, hf, rfl⟩
  exact ⟨d, ⟨hd, hd'.trans h⟩, f, hf, rfl⟩

private theorem linear_loss {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a ^ n ≤ (n + 1 : ℝ) * b ^ n) : a ≤ b :=
  TensorSpectrum.le_of_pow_le_polynomial_mul_pow b a 1 1 hb ha zero_lt_one zero_le_one
    (fun n _ => by simpa only [Real.rpow_one, one_mul] using h n)

theorem normalize_hom {R : Type*} [CommSemiring R] [PartialOrder R]
    (hadd : ∀ x y z : R, x ≤ y → x + z ≤ y + z) (hz0 : ∀ x : R, 0 ≤ x)
    (g : R →* ℝ)
    (hm : Monotone g) (hz : g 0 = 0) (ha : ∀ a b, g (a + b) ≤ g a + g b)
    {p : ℝ} (hp : 0 < p) (hn : ∀ n : ℕ, g n = (n : ℝ) ^ p) :
    ∃ f : R →+* ℝ, Monotone f ∧ ∀ a, f a = g a ^ p⁻¹ := by
  have h0 (a) : 0 ≤ g a := hz ▸ hm (hz0 a)
  let j : R →* ℝ :=
    { toFun := fun a => g a ^ p⁻¹
      map_one' := by rw [map_one, Real.one_rpow]
      map_mul' := fun a b => by rw [g.map_mul, Real.mul_rpow (h0 a) (h0 b)] }
  have j0 (a) : 0 ≤ j a := Real.rpow_nonneg (h0 a) _
  have jm : Monotone j := fun a _ h =>
    Real.rpow_le_rpow (h0 a) (hm h) (inv_nonneg.mpr hp.le)
  have jn (n : ℕ) : j n = (n : ℝ) := by
    change g n ^ p⁻¹ = _
    rw [hn, Real.rpow_rpow_inv (Nat.cast_nonneg _) hp.ne']
  have sum_le (U : Finset ℕ) (A : ℕ → R) :
      g (∑ i ∈ U, A i) ≤ ∑ i ∈ U, g (A i) := by
    induction U using Finset.induction_on with
    | empty => simp [hz]
    | insert i U hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (ha _ _).trans (add_le_add le_rfl ih)
  have ja (x y : R) : j (x + y) = j x + j y := by
    let A (n i : ℕ) := x ^ i * y ^ (n - i) * (n.choose i : R)
    let U (n : ℕ) := Finset.range (n + 1)
    have e (n : ℕ) : (x + y) ^ n = ∑ i ∈ U n, A n i := add_pow x y n
    have e' (n : ℕ) : (j x + j y) ^ n = ∑ i ∈ U n, j (A n i) := by
      simp only [A, U, j.map_mul, map_pow, jn, add_pow]
    have hs := add_nonneg (j0 x) (j0 y)
    apply le_antisymm
    · apply (Real.rpow_inv_le_iff_of_pos (h0 _) hs hp).mpr
      apply linear_loss (h0 _) (Real.rpow_nonneg hs _)
      intro n
      rw [← map_pow, e, Real.rpow_pow_comm hs]
      refine (sum_le _ _).trans ?_
      have hl (i : ℕ) (hi : i ∈ U n) : g (A n i) ≤ ((j x + j y) ^ n) ^ p := by
        apply (Real.rpow_inv_le_iff_of_pos (h0 _) (pow_nonneg hs n) hp).mp
        change j (A n i) ≤ _
        rw [e']
        exact Finset.single_le_sum (fun i _ => j0 (A n i)) hi
      simpa [U, nsmul_eq_mul] using Finset.sum_le_card_nsmul (U n) _ _ hl
    · apply linear_loss hs (j0 _)
      intro n
      rw [e', ← map_pow, e]
      have hl (i : ℕ) (hi : i ∈ U n) : j (A n i) ≤ j (∑ t ∈ U n, A n t) := by
        apply jm
        rw [← Finset.add_sum_erase (U n) (A n) hi, add_comm]
        exact (zero_add _).symm.trans_le (hadd 0 _ (A n i) (hz0 _))
      simpa [U, nsmul_eq_mul] using Finset.sum_le_card_nsmul (U n) _ _ hl
  exact ⟨{ j with map_add' := ja, map_zero' := by simpa using jn 0 }, jm, fun _ => rfl⟩

open scoped NNReal in
theorem zero_ordinary [Nontrivial S] {D : ℝ} (hD : 0 ≤ D) :
    (0 : Tensor K S → ℝ) ∈ ordinary K S D := by
  have h (a b : ℕ) (hab : (a : Tensor K S) ≤ b) : (a : ℝ≥0) ≤ b :=
    Nat.cast_le.mpr ((natCast_le_iff _ _).mp hab)
  obtain ⟨g, hg, _⟩ := Spectrum.extension add_le_add_right mul_le_mul_left zero_le
    one_le exists_bound (Nat.castRingHom (Tensor K S)) (Nat.castRingHom ℝ≥0) h
  exact ⟨0, ⟨le_rfl, hD⟩, NNReal.toRealHom.comp g, hg, funext fun _ => (zero_mul _).symm⟩

variable [DecidableEq S] [DecidableEq T]

private theorem diagonal_cost [Nonempty S] (x : S → T) (c : S)
    (f : Tensor K T →+* ℝ) (hf : Monotone f) :
    Real.log (f (place x (2 : Tensor K S))) / Real.log 2 ≤ ∑ i, dist f (x i) (x c) := by
  let A := Raw.shared K (Finset.univ : Finset S) 2
  have e : ofRaw A = 2 := shared_all K 2
  have h : ofRaw A ≠ 0 := by
    have hn := natCast_le (K := K) (S := S) (by decide : 1 ≤ 2)
    rw [Nat.cast_one, Nat.cast_ofNat, ← e] at hn
    exact fun hz => one_ne_zero (le_antisymm (hn.trans_eq hz) (zero_le _))
  let y := fun _ : S => x c
  have hy : place y (ofRaw A) = 1 := by
    change place y (shared K _ _) = _
    rw [place_shared, Finset.image_const Finset.univ_nonempty (x c)]
    simpa [wire] using wire_self K (x c) (n := 2) (by decide)
  have hd := (le_abs_self _).trans (price_transport f hf A h x y)
  rw [hy, e, map_one, Real.log_one, sub_zero] at hd
  have hc (s : S) : Fintype.card (A.leg s) = 2 := Fintype.card_fin 2
  rw [div_le_iff₀ (Real.log_pos (by norm_num)), Finset.sum_mul]
  simpa only [hc, Nat.cast_ofNat, y] using hd

variable [Nontrivial S]

/-- The scale on the marked sites is bounded by the total cost of moving
each leg of their binary diagonal to one common site. -/
theorem ordinary_restrict {D E : ℝ} {P : Tensor K T → ℝ}
    (hP : P ∈ ordinary K T D) (x : S → T)
    (he : ∀ i j, P (wire K (x i) (x j) 2) ≤ E) :
    (P ∘ place x) ∈ ordinary K S (E * Fintype.card S) := by
  obtain ⟨d, ⟨hd, _⟩, f, hf, rfl⟩ := hP
  let g : Tensor K S →* ℝ :=
    { toFun := fun A => f (place x A)
      map_one' := by rw [place_one, f.map_one]
      map_mul' := fun A B => by rw [place_mul, f.map_mul] }
  have hm : Monotone g := hf.comp (place_mono x)
  have hz : g 0 = 0 := by change f (place x 0) = _; rw [place_zero, f.map_zero]
  have ha (a b) : g (a + b) ≤ g a + g b :=
    (hf (place_add_le x a b)).trans_eq (f.map_add _ _)
  have hu (n : ℕ) : g (n : Tensor K S) ≤ (n : ℝ) := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (ha _ _).trans (add_le_add ih g.map_one.le)
  obtain ⟨p, hp, _, hn⟩ := TensorSpectrum.exists_power_of_monotone_multiplicative
    (fun n => g (n : Tensor K S))
    (fun _ _ _ _ => by rw [Nat.cast_mul, g.map_mul])
    (fun _ _ _ h => hm (natCast_le h))
    (fun n h => ⟨by simpa using hm (natCast_le h), hu n⟩)
  have ep : Real.log (g 2) / Real.log 2 = p := by
    have e := hn 2 (by decide)
    simp only [Nat.cast_ofNat] at e
    rw [e, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  let c := Classical.arbitrary S
  have hb : d * p ≤ E * Fintype.card S := calc
    _ ≤ d * ∑ i, dist f (x i) (x c) :=
      mul_le_mul_of_nonneg_left (ep ▸ diagonal_cost x c f hf) hd
    _ = ∑ i, d * dist f (x i) (x c) := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : S, E := Finset.sum_le_sum fun i _ => he i c
    _ = _ := by simp [mul_comm]
  rcases hp.eq_or_lt with rfl | hp
  · have ez : values d f ∘ place x = 0 := by
      funext a
      change d * (Real.log (g a) / Real.log 2) = 0
      by_cases h : a = 0
      · simp [h, hz]
      obtain ⟨n, h'⟩ := exists_bound a
      have hl : 1 ≤ g a := by simpa using hm (one_le a h)
      have hh := hm (h'.trans (natCast_le (Nat.le_succ n)))
      rw [hn (n + 1) (by omega), Real.rpow_zero] at hh
      rw [le_antisymm hh hl, Real.log_one, zero_div, mul_zero]
    rw [ez]
    exact zero_ordinary (by simpa using hb)
  · have hn' (n : ℕ) : g n = (n : ℝ) ^ p := by
      cases n with
      | zero => simp [hz, Real.zero_rpow hp.ne']
      | succ n => exact hn _ (by omega)
    obtain ⟨j, hj, ej⟩ := normalize_hom add_le_add_right zero_le g hm hz ha hp hn'
    refine ⟨d * p, ⟨mul_nonneg hd hp.le, hb⟩, j, hj, ?_⟩
    funext a
    change d * (Real.log (g a) / Real.log 2) = d * p * (Real.log (j a) / Real.log 2)
    by_cases h : a = 0
    · simp [h, hz]
    have hg : 0 < g a := price_place_pos f hf x h
    rw [ej, Real.log_rpow hg, mul_assoc, ← mul_div_assoc p, ← mul_assoc p,
      mul_inv_cancel₀ hp.ne', one_mul]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-! # Limits of spectral wire metrics -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Filter Topology

def WireModels (K Y : Type) [Field K] [PseudoMetricSpace Y] : Prop :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] (z : B → Y) (D : ℝ),
    0 < D → (∀ i j, dist (z i) (z j) ≤ D) →
    ∃ P : Tensor K B → ℝ, (P = 0 ∨ P ∈ Tensor.ordinary K B (D * Fintype.card B)) ∧
      ∀ i j, P (Tensor.wire K i j 2) = dist (z i) (z j)

namespace WireModels
variable {K X Y B : Type} [Field K] [PseudoMetricSpace X] [PseudoMetricSpace Y]

private theorem point [Fintype B] [DecidableEq B] [Nontrivial B] (h : WireModels K Y) (z : B → Y) :
    ∃ d : ℝ, 0 ≤ d ∧ ∃ f : Tensor K B →+* ℝ, Monotone f ∧
      ∀ i j, dist (z i) (z j) = d * Tensor.dist f i j := by
  obtain ⟨D, hD⟩ := (Set.finite_range (fun p : B × B => dist (z p.1) (z p.2))).bddAbove
  have hb (i j : B) : dist (z i) (z j) ≤ max D 1 := (hD ⟨(i, j), rfl⟩).trans (le_max_left _ _)
  obtain ⟨P, hP, he⟩ := h B z _ (zero_lt_one.trans_le (le_max_right _ _)) hb
  have hp : P ∈ Tensor.ordinary K B (max D 1 * Fintype.card B) := by
    rcases hP with rfl | hp
    · exact Tensor.zero_ordinary (by positivity)
    · exact hp
  obtain ⟨d, hd, f, hf, rfl⟩ := hp
  exact ⟨d, hd.1, f, hf, fun i j => (he i j).symm⟩

theorem busemann (h : WireModels K Y) : Busemann Y := by
  intro t x y m a b n hx ha
  let z := ![x, y, m, a, b, n]
  obtain ⟨d, hd, f, hf, he⟩ := point h z
  change Divides t (z 0) (z 1) (z 2) at hx
  change Divides t (z 3) (z 4) (z 5) at ha
  change dist (z 2) (z 5) ≤ (1 - t.val) * dist (z 0) (z 3) + t.val * dist (z 1) (z 4)
  simp only [Divides, he] at hx ha ⊢
  rcases hd.eq_or_lt with rfl | hd
  · simp
  have cancel {u v w : ℝ} (h : d * u = w * (d * v)) : u = w * v :=
    mul_left_cancel₀ hd.ne' (h.trans (mul_left_comm _ _ _))
  have H := Tensor.busemann f hf (cancel hx.1) (cancel hx.2) (cancel ha.1) (cancel ha.2)
  linarith only [mul_le_mul_of_nonneg_left H hd.le]

theorem cuts (h : WireModels K Y) (hc : Sphere.ShiftedCrossing K) : CutBound (dist : Y → Y → ℝ) := by
  intro x x' y y' z z' w w' t u α β ht hu ha hb hq
  let e := ![x, x', y, y', z, z', w, w']
  obtain ⟨d, hd, f, hf, he⟩ := point h e
  have H := shifted_metric hc f hf 0 1 2 3 4 5 6 7 t u α β ht hu ha hb hq
  rcases H with h | h
  · left
    change t * (dist (e 0) (e 1) - dist (e 0) (e 4) - dist (e 1) (e 5)) +
      u * (dist (e 2) (e 3) - dist (e 2) (e 4) - dist (e 3) (e 5)) ≤ α * dist (e 4) (e 5)
    simp only [he]
    linarith only [mul_le_mul_of_nonneg_left h hd]
  · right
    change t * (dist (e 0) (e 1) - dist (e 0) (e 6) - dist (e 1) (e 7)) +
      u * (dist (e 2) (e 3) - dist (e 2) (e 7) - dist (e 3) (e 6)) ≤ β * dist (e 6) (e 7)
    simp only [he]
    linarith only [mul_le_mul_of_nonneg_left h hd]

/-- Finite models persist under pointwise limits of rescaled distances. -/
theorem limit (h : WireModels K X) (u : Ultrafilter ℕ) (x : ℕ → Y → X)
    (hh : ∀ a b, Tendsto (fun n : ℕ => ((n : ℝ) + 1) * dist (x n a) (x n b))
      (u : Filter ℕ) (𝓝 (dist a b))) : WireModels K Y := by
  intro B _ _ _ z D _ hz
  rcases subsingleton_or_nontrivial B with hB | hB
  · refine ⟨0, Or.inl rfl, fun i j => ?_⟩
    rw [Subsingleton.elim i j, dist_self]
    rfl
  choose d hd f hf he using fun n => point h (x n ∘ z)
  let P (n : ℕ) := Tensor.values (((n : ℝ) + 1) * d n) (f n)
  have hp (n : ℕ) : P n ∈ Tensor.ordinary K B (((n : ℝ) + 1) * d n) :=
    ⟨_, ⟨mul_nonneg (by positivity) (hd n), le_rfl⟩, f n, hf n, rfl⟩
  have hw (i j : B) : Tendsto (fun n => P n (Tensor.wire K i j 2))
      (u : Filter ℕ) (𝓝 (dist (z i) (z j))) := by
    refine (hh _ _).congr' (Eventually.of_forall fun n => ?_)
    change ((n : ℝ) + 1) * dist ((x n ∘ z) i) ((x n ∘ z) j) =
      ((n : ℝ) + 1) * d n * Tensor.dist (f n) i j
    rw [he, mul_assoc]
  have hb : ∀ᶠ n in (u : Filter ℕ), P n ∈ Tensor.ordinary K B ((D + 1) * Fintype.card B) := by
    have hd : ∀ᶠ n in (u : Filter ℕ), ∀ i j, P n (Tensor.wire K i j 2) ≤ D + 1 :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        (hw i j).eventually (eventually_le_nhds ((hz i j).trans_lt (lt_add_one D)))
    filter_upwards [hd] with n hn
    simpa only [Function.comp_def, Tensor.place_id] using Tensor.ordinary_restrict (hp n) id hn
  obtain ⟨Q, hQ, hq⟩ := (Tensor.compact_ordinary _).ultrafilter_le_nhds'
    (u.map P) (Filter.mem_map.mpr hb)
  have eq (i j : B) : Q (Tensor.wire K i j 2) = dist (z i) (z j) :=
    tendsto_nhds_unique (tendsto_pi_nhds.mp hq _) (hw i j)
  refine ⟨Q, Or.inr ?_, eq⟩
  have h' := Tensor.ordinary_restrict hQ id fun i j => (eq i j).le.trans (hz i j)
  simpa only [Function.comp_def, Tensor.place_id] using h'

end WireModels
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Compatible prices from finite wire models

For fixed marks, the possible compatible prices on them form a
directed family of compact sets as further names are prescribed.
Extension of scalars therefore only needs to preserve wire models.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
open scoped NNReal

variable {K L S : Type} [Field K] [Field L] [Fintype S] [DecidableEq S]

theorem map_wire (φ : K →+* L) (x y : S) (n : ℕ) :
    map φ (wire K x y n) = wire L x y n := by
  apply ofRaw_eq
  refine Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s j => ?_
  change Fin n at i j
  change φ (if j = Raw.port {x, y} s i then 1 else 0) = if j = Raw.port {x, y} s i then 1 else 0
  split <;> simp

omit [DecidableEq S] in
theorem extend_field_real [Nonempty S] [Algebra K L] (f : Tensor K S →+* ℝ) (hf : Monotone f) :
    ∃ g : Tensor L S →+* ℝ, Monotone g ∧ ∀ A, g (map (algebraMap K L) A) = f A := by
  have h (A : Tensor K S) : 0 ≤ f A := by simpa using hf (zero_le A)
  let g : Tensor K S →+* ℝ≥0 :=
    { toFun := fun A => ⟨f A, h A⟩
      map_zero' := Subtype.ext (map_zero f)
      map_one' := Subtype.ext (map_one f)
      map_add' := fun a b => Subtype.ext (f.map_add a b)
      map_mul' := fun a b => Subtype.ext (f.map_mul a b) }
  obtain ⟨p, hp, he⟩ := extend_field L g hf
  exact ⟨NNReal.toRealHom.comp p, hp, fun A => congrArg NNReal.toReal (he A)⟩

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Set

variable {K S Y : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]

theorem WireModels.extend_field [PseudoMetricSpace Y] (h : WireModels K Y)
    (L : Type) [Field L] [Algebra K L] : WireModels L Y := by
  intro B _ _ _ z D hp hb
  obtain ⟨P, h | ⟨d, hd, f, hf, rfl⟩, he⟩ := h B z D hp hb
  · rw [h] at he
    exact ⟨0, Or.inl rfl, he⟩
  · obtain ⟨g, hg, eg⟩ := Tensor.extend_field_real (L := L) f hf
    refine ⟨Tensor.values d g, .inr ⟨d, hd, g, hg, rfl⟩, fun i j => ?_⟩
    rw [← he i j, Tensor.values, Tensor.values, ← eg, Tensor.map_wire]

variable [MetricSpace Y]

theorem SpectralSpace.wireModels (h : SpectralSpace K Y) : WireModels K Y := by
  intro B _ _ _ x D hd hb
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact ⟨0, .inl rfl, fun i j => by rw [Subsingleton.elim i j, dist_self]; rfl⟩
  obtain ⟨P, _, hp⟩ := h B x
  have hz (i j : B) := (hb i j).trans (show D ≤ 2 * D by linarith)
  obtain ⟨Q, hQ, _, eq⟩ := (hp D hd hb).2 B x (fun i j => by cases i <;> cases j <;> exact hz _ _)
  have he (i j : B) : Q (Tensor.wire K (.inl i) (.inl j) 2) = dist (x i) (x j) := eq _ _
  exact ⟨Q ∘ Tensor.place Sum.inl,
    .inr (Tensor.ordinary_restrict hQ Sum.inl fun i j => (he i j).le.trans (hb i j)),
    fun i j => by rw [Function.comp_apply, Tensor.place_wire, he]⟩

private structure More (Y : Type) where
  U : Type
  [finiteSites : Fintype U]
  [eqSites : DecidableEq U]
  [inh : Nonempty U]
  z : U → Y

attribute [instance] More.finiteSites More.eqSites More.inh

private instance (s : More Y) : Nontrivial (S ⊕ s.U) :=
  ⟨.inl (Classical.arbitrary _), .inr (Classical.arbitrary _), by simp⟩

private def feasible (x : S → Y) (s : More Y) : Set (Tensor K S → ℝ) :=
  {P | ∃ D Q, Q ∈ Tensor.ordinary K (S ⊕ s.U) D ∧ (∀ A, Q (Tensor.pad s.U A) = P A) ∧
    ∀ i j, Q (Tensor.wire K i j 2) = dist (Sum.elim x s.z i) (Sum.elim x s.z j)}

private theorem feasible_bound (x : S → Y) (s : More Y) {P : Tensor K S → ℝ}
    (h : P ∈ feasible x s) (E : ℝ) (he : ∀ i j, dist (Sum.elim x s.z i) (Sum.elim x s.z j) ≤ E) :
    ∃ Q ∈ Tensor.ordinary K (S ⊕ s.U) (E * Fintype.card (S ⊕ s.U)),
      (∀ A, Q (Tensor.pad s.U A) = P A) ∧
      ∀ i j, Q (Tensor.wire K i j 2) = dist (Sum.elim x s.z i) (Sum.elim x s.z j) := by
  obtain ⟨_, Q, hQ, hp, hw⟩ := h
  refine ⟨Q, ?_, hp, hw⟩
  have h' := Tensor.ordinary_restrict hQ id fun i j => (hw i j).le.trans (he i j)
  simpa only [Function.comp_def, Tensor.place_id] using h'

omit [DecidableEq S] [Nonempty S] in
private theorem diameter_bound (z : S → Y) : ∃ D > 0, ∀ i j, dist (z i) (z j) ≤ D := by
  obtain ⟨D, hD⟩ := (Set.finite_range (fun p : S × S => dist (z p.1) (z p.2))).bddAbove
  exact ⟨max D 1, zero_lt_one.trans_le (le_max_right _ _),
    fun i j => (hD ⟨(i, j), rfl⟩).trans (le_max_left _ _)⟩

private theorem feasible_compact (x : S → Y) (s : More Y) : IsCompact (feasible (K := K) x s) := by
  let z := Sum.elim x s.z
  obtain ⟨D, _, hd⟩ := diameter_bound z
  let V := Tensor.ordinary K (S ⊕ s.U) (D * Fintype.card (S ⊕ s.U)) ∩
    {Q | ∀ i j, Q (Tensor.wire K i j 2) = dist (z i) (z j)}
  have hc : IsCompact V := by
    apply (Tensor.compact_ordinary _).inter_right
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_apply _) continuous_const
  let p (Q : Tensor K (S ⊕ s.U) → ℝ) := Q ∘ Tensor.pad s.U
  have hp : feasible x s = p '' V := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, he, hw⟩ := feasible_bound x s h D hd
      exact ⟨Q, ⟨hQ, hw⟩, funext he⟩
    · rintro ⟨Q, ⟨hQ, hw⟩, rfl⟩
      exact ⟨_, Q, hQ, fun _ => rfl, hw⟩
  rw [hp]
  exact hc.image (continuous_pi fun _ => continuous_apply _)

private theorem feasible_mono (x : S → Y) (s t : More Y) (e : s.U → t.U)
    (he : ∀ i, t.z (e i) = s.z i) : feasible (K := K) x t ⊆ feasible x s := by
  rintro P ⟨_, Q, hQ, hp, hw⟩
  let f := Sum.map (id : S → S) e
  have hf (i) : Sum.elim x t.z (f i) = Sum.elim x s.z i := by
    cases i with
    | inl => rfl
    | inr => exact he _
  have H (i j) : Q (Tensor.wire K (f i) (f j) 2) = dist (Sum.elim x s.z i) (Sum.elim x s.z j) := by
    rw [hw, hf, hf]
  obtain ⟨D, _, hd⟩ := diameter_bound (Sum.elim x s.z)
  refine ⟨_, Q ∘ Tensor.place f, Tensor.ordinary_restrict hQ f (fun i j => (H i j).le.trans (hd i j)),
    fun A => ?_, fun i j => by rw [Function.comp_apply, Tensor.place_wire, H]⟩
  rw [Function.comp_apply, ← Tensor.place_inl, ← Tensor.place_comp,
    show f ∘ Sum.inl = Sum.inl from rfl, Tensor.place_inl, hp]

theorem WireModels.spectralSpace (h : WireModels K Y) : SpectralSpace K Y := by
  intro S _ _ _ x
  let V := feasible (K := K) x
  let _ : Nonempty (More Y) := ⟨⟨S, x⟩⟩
  have hc (s) := feasible_compact (K := K) x s
  have hn (s) : (V s).Nonempty := by
    obtain ⟨D, hd, hb⟩ := diameter_bound (Sum.elim x s.z)
    obtain ⟨Q, hQ, he⟩ := h _ _ D hd hb
    have ho : Q ∈ Tensor.ordinary K (S ⊕ s.U) (D * Fintype.card (S ⊕ s.U)) :=
      hQ.elim (fun e => e.symm ▸ Tensor.zero_ordinary (by positivity)) id
    exact ⟨Q ∘ Tensor.pad s.U, _, Q, ho, fun _ => rfl, he⟩
  have hd : Directed (· ⊇ ·) V := by
    intro s t
    let u : More Y := ⟨s.U ⊕ t.U, Sum.elim s.z t.z⟩
    exact ⟨u, feasible_mono x s u Sum.inl fun _ => rfl, feasible_mono x t u Sum.inr fun _ => rfl⟩
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    V hd hn hc (fun s => (hc s).isClosed)
  have hp (s) := Set.mem_iInter.mp hP s
  refine ⟨P, ?_, fun D _ hD => ⟨hD, ?_⟩⟩
  · obtain ⟨_, Q, _, e, w⟩ := hp ⟨S, x⟩
    intro a b
    rw [← e, ← Tensor.place_inl, Tensor.place_wire]
    exact w _ _
  · intro U _ _ _ z hz
    exact feasible_bound x ⟨U, z⟩ (hp _) _ hz

theorem SpectralSpace.extend_field (h : SpectralSpace K Y) (L : Type) [Field L] [Algebra K L] :
    SpectralSpace L Y :=
  (h.wireModels.extend_field L).spectralSpace

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Prices.Motion.ScaleSlope -/

section
/-!
# A supporting slope for the displacement profile

Minimize the distance to the fixed set plus a small linear tilt. This
gives a supporting line of strictly negative slope at the chosen
radius without differentiating the distance to the moving fixed set.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

open Filter Set
open scoped Topology

/-- Convexity at rational triples is enough for decreasing profiles. -/
def RationalSecants (R : ℝ → ℝ) : Prop :=
  ∀ a b c : ℚ, 0 < a → a < b → b < c →
    ((c : ℝ) - a) * R b ≤ ((c : ℝ) - b) * R a + ((b : ℝ) - a) * R c

theorem RationalSecants.real {R : ℝ → ℝ} (h : RationalSecants R)
    (hm : AntitoneOn R (Ioi 0)) {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (c - a) * R b ≤ (c - b) * R a + (b - a) * R c := by
  obtain ⟨x, _, hx, lx⟩ := Real.exists_seq_rat_strictAnti_tendsto a
  obtain ⟨y, _, hy, ly⟩ := Real.exists_seq_rat_strictMono_tendsto b
  obtain ⟨z, _, hz, lz⟩ := Real.exists_seq_rat_strictAnti_tendsto c
  apply le_of_tendsto_of_tendsto ((lz.sub lx).mul_const (R b))
    (((lz.sub ly).mul_const (R a)).add ((ly.sub lx).mul_const (R c)))
  filter_upwards [lx.eventually_lt ly hab] with n hxy
  have hyz := (hy n).trans (hbc.trans (hz n))
  have hx0 := ha.trans (hx n)
  have hy0 := hx0.trans hxy
  have hc0 := (ha.trans hab).trans hbc
  have huv := h (x n) (y n) (z n) (by exact_mod_cast hx0)
    (by exact_mod_cast hxy) (by exact_mod_cast hyz)
  have h₁ := hm hy0 (ha.trans hab) (hy n).le
  have h₂ := hm ha hx0 (hx n).le
  have h₃ := hm hc0 (hc0.trans (hz n)) (hz n).le
  exact (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (hxy.trans hyz).le)).trans
    (huv.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hyz.le))
      (mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hxy.le))))

/-- Uniform two-sided little-o estimate at the onset of displacement. -/
def Kink (R : ℝ → ℝ) (r k : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
    |R (r + h) - k * max (-h) 0| ≤ ε * |h|

private theorem kink_of_support {R : ℝ → ℝ} (h : RationalSecants R)
    (hm : AntitoneOn R (Ioi 0)) {a r c : ℝ} (ha : 0 < a) (har : a < r) (hc : 0 < c)
    (hs : ∀ x ∈ Ico a r, c * (r - x) ≤ R x) (hz : ∀ x, r ≤ x → R x = 0) :
    ∃ k, 0 < k ∧ Kink R r k := by
  let q (x : ℝ) := R x / (r - x)
  let S := q '' Ico a r
  have hn : S.Nonempty := ⟨_, a, ⟨le_rfl, har⟩, rfl⟩
  have hb : c ∈ lowerBounds S := by
    rintro _ ⟨x, hx, rfl⟩
    exact (le_div_iff₀ (sub_pos.mpr hx.2)).mpr (hs x hx)
  let k := sInf S
  refine ⟨k, hc.trans_le (le_csInf hn hb), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := exists_lt_of_csInf_lt hn (show k < k + ε by linarith)
  refine ⟨r - x, sub_pos.mpr hx.2, fun v hv => ?_⟩
  rcases lt_or_ge v 0 with hv' | hv'
  · have hl : x < r + v := by linarith [(abs_lt.mp hv).1]
    have hu : r + v < r := by linarith
    have hlow := csInf_le (show BddBelow S from ⟨c, hb⟩)
      (show q (r + v) ∈ S from ⟨r + v, ⟨hx.1.trans hl.le, hu⟩, rfl⟩)
    have hhi : q (r + v) ≤ q x := by
      apply (div_le_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hx.2)).mpr
      have hd := h.real hm (ha.trans_le hx.1) hl hu
      rw [hz r le_rfl] at hd
      linarith only [hd]
    have lo := (le_div_iff₀ (sub_pos.mpr hu)).mp hlow
    have hi := (div_le_iff₀ (sub_pos.mpr hu)).mp (hhi.trans he.le)
    rw [abs_of_neg hv', max_eq_left (neg_nonneg.mpr hv'.le), abs_of_nonneg (by linarith)]
    linarith
  · rw [hz _ (by linarith), max_eq_right (neg_nonpos.mpr hv'), mul_zero, sub_zero, abs_zero]
    positivity

/-- Each radius t selects a profile R t vanishing from that radius on.
Its earlier values bound the change in the projection distance f. -/
theorem first_displacement {R : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b M : ℝ}
    (ha : 0 < a) (hab : a < b) (hf : f b < f a)
    (hs : ∀ t ∈ Icc a b, RationalSecants (R t))
    (hm : ∀ t ∈ Icc a b, AntitoneOn (R t) (Ioi 0))
    (hz : ∀ t ∈ Icc a b, ∀ x, t ≤ x → R t x = 0)
    (hM : ∀ t ∈ Icc a b, R t (a / 2) ≤ M)
    (hp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      f t ≤ f s ∧ f s - f t ≤ R t s) :
    ∃ r ∈ Ioc a b, ∃ k : ℝ, 0 < k ∧ Kink (R r) r k := by
  let L := (|M| + 1) / (a / 2)
  have hL : 0 < L := by unfold L; positivity
  have bound {s t : ℝ} (hs' : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      f s - f t ≤ L * (t - s) := by
    rcases hst.eq_or_lt with rfl | hst
    · simp
    have H := (hs t ht).real (hm t ht) (half_pos ha) (by linarith [hs'.1]) hst
    rw [hz t ht t le_rfl, mul_zero, add_zero] at H
    obtain ⟨h₁, h₂⟩ := hp s hs' t ht hst.le
    have h₃ := mul_le_mul (show a / 2 ≤ t - a / 2 by linarith [ht.1]) h₂
      (sub_nonneg.mpr h₁) (show 0 ≤ t - a / 2 by linarith [ht.1])
    have h₄ := mul_le_mul_of_nonneg_left ((hM t ht).trans
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) (sub_nonneg.mpr hst.le)
    unfold L
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos ha)]
    linarith only [H, h₃, h₄]
  have cont : ContinuousOn f (Icc a b) := by
    apply Metric.continuousOn_iff.mpr
    intro t ht ε hε
    refine ⟨ε / L, div_pos hε hL, fun s hs' hst => ?_⟩
    rw [Real.dist_eq, lt_div_iff₀ hL] at hst
    rw [Real.dist_eq]
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hst
      rw [abs_of_nonneg (sub_nonneg.mpr (hp s hs' t ht h).1)]
      linarith only [bound hs' ht h, hst]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hst
      rw [abs_of_nonpos (sub_nonpos.mpr (hp t ht s hs' h).1)]
      linarith only [bound ht hs' h, hst]
  let c := (f a - f b) / (2 * (b - a))
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  have he : c * (2 * (b - a)) = f a - f b := div_mul_cancel₀ _ (by linarith)
  obtain ⟨r, hr, hr'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
    (show ContinuousOn (fun t => f t + c * t) _ from cont.add (continuousOn_const.mul continuousOn_id))
  have har : a < r := by
    rcases hr.1.eq_or_lt with rfl | h
    · have h : f a + c * a ≤ f b + c * b := hr' ⟨hab.le, le_rfl⟩
      linarith
    · exact h
  refine ⟨r, ⟨har, hr.2⟩, kink_of_support (hs r hr) (hm r hr) ha har hc ?_ (hz r hr)⟩
  intro x hx
  have hx' : x ∈ Icc a b := ⟨hx.1, hx.2.le.trans hr.2⟩
  have hl : f r + c * r ≤ f x + c * x := hr' hx'
  linarith only [hl, (hp x hx' r hr hx.2.le).2]

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

/-!
# Finite realizations of geodesic expressions

Every finite set of expressions can be realized at one spectral point.
When a missing expression is added, all previously correct expressions
keep their original sites and prices.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Tensor

def SpectralComparison (K : Type) [Field K] : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (f : Tensor K S →+* ℝ),
    Monotone f → ∀ (a m b : S) (u : Fraction), Between f a m b u →
      ∀ z : S, Tensor.dist f m z ^ 2 ≤ (1 - u.val) * Tensor.dist f a z ^ 2 +
        u.val * Tensor.dist f b z ^ 2 - u.val * (1 - u.val) * Tensor.dist f a b ^ 2

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]

structure TermModel (f : Tensor K S →+* ℝ) where
  Site : Type
  [finiteSites : Fintype Site]
  [decEq : DecidableEq Site]
  [inh : Nonempty Site]
  g : Tensor K Site →+* ℝ
  mono : Monotone g
  point : Term S → Site
  initial : ∀ A, g (place (point ∘ Term.mark) A) = f A

attribute [instance] TermModel.finiteSites TermModel.decEq TermModel.inh

namespace TermModel
variable {f : Tensor K S →+* ℝ}

def start (hf : Monotone f) : TermModel f where
  Site := S
  g := f
  mono := hf
  point
    | .mark i => i
    | .seg .. => Classical.arbitrary S
  initial A := congrArg f (place_id A)

def Valid (M : TermModel f) : Term S → Prop := Fits (values 1 M.g) M.point

omit [Nonempty S] in
theorem valid_iff (M : TermModel f) (t : Fraction) (a b : Term S) :
    M.Valid (.seg t a b) ↔ M.Valid a ∧ M.Valid b ∧
      Between M.g (M.point a) (M.point (.seg t a b)) (M.point b) t := by
  simp only [Valid, Fits, AtFraction, Between, gap, values, Tensor.dist, one_mul]

omit [Nonempty S] in
private theorem append (M : TermModel f) (t : Fraction) (a b : Term S)
    (ha : M.Valid a) (hb : M.Valid b) :
    ∃ N : TermModel f, N.Valid (.seg t a b) ∧ ∀ c, M.Valid c → N.Valid c := by
  classical
  let d := Term.seg t a b
  by_cases h : M.Valid d
  · exact ⟨M, h, fun _ h => h⟩
  obtain ⟨g, hg, he, hd, _⟩ := geodesic M.g M.mono
    (fun _ : Unit => M.point a) (fun _ => M.point b) t.2.1 t.2.2
  let p (c : Term S) : M.Site ⊕ Unit := if c = d then .inr () else .inl (M.point c)
  have pm : p ∘ Term.mark = Sum.inl ∘ (M.point ∘ Term.mark) := by
    funext i
    simp [p, d]
  let N : TermModel f :=
    { Site := M.Site ⊕ Unit, g := g, mono := hg, point := p
      initial := fun A => by rw [pm, place_comp, place_inl, he, M.initial] }
  have keep (c : Term S) (hc : M.Valid c) : N.point c = .inl (M.point c) :=
    if_neg (fun hcd : c = d => h (hcd ▸ hc))
  have preserve (c : Term S) (hc : M.Valid c) : N.Valid c := by
    induction c with
    | mark => trivial
    | seg v s r ih ik =>
      obtain ⟨hs, hr, hu⟩ := (M.valid_iff v s r).mp hc
      refine (N.valid_iff v s r).mpr ⟨ih hs, ik hr, ?_⟩
      rw [keep _ hc, keep s hs, keep r hr]
      change Between g _ _ _ _
      simpa only [Between, dist_pad he] using hu
  refine ⟨N, (N.valid_iff t a b).mpr ⟨preserve a ha, preserve b hb, ?_⟩, preserve⟩
  rw [keep a ha, keep b hb]
  have hp : N.point d = .inr () := if_pos rfl
  rw [hp]
  exact hd ()

omit [Nonempty S] in
private theorem add_term (a : Term S) (M : TermModel f) :
    ∃ N : TermModel f, N.Valid a ∧ ∀ b, M.Valid b → N.Valid b := by
  induction a generalizing M with
  | mark => exact ⟨M, trivial, fun _ h => h⟩
  | seg u a b ha hb =>
    obtain ⟨L, hL, hl⟩ := ha M
    obtain ⟨N, hN, hn⟩ := hb L
    obtain ⟨P, hp, keep⟩ := N.append u a b (hn a hL) hN
    exact ⟨P, hp, fun i hi => keep i (hn i (hl i hi))⟩

theorem exists_model (hf : Monotone f) (w : Finset (Term S)) :
    ∃ M : TermModel f, ∀ a ∈ w, M.Valid a := by
  classical
  induction w using Finset.induction_on with
  | empty => exact ⟨start hf, by simp⟩
  | insert a w _ ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨N, hN, hn⟩ := add_term a M
    refine ⟨N, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hN
    · exact hn b (hM b hb)

theorem same_distance (M N : TermModel f) {a b : Term S}
    (ha : M.Valid a) (hb : M.Valid b) (ha' : N.Valid a) (hb' : N.Valid b) :
    Tensor.dist M.g (M.point a) (M.point b) = Tensor.dist N.g (N.point a) (N.point b) := by
  have h : Agree (values 1 M.g) (values 1 N.g) (M.point ∘ Term.mark) (N.point ∘ Term.mark) :=
    fun A => by rw [values, values, M.initial, N.initial]
  have e := terms_determine (D := 1) (E := 1)
    ⟨1, ⟨zero_le_one, le_rfl⟩, M.g, M.mono, rfl⟩
    ⟨1, ⟨zero_le_one, le_rfl⟩, N.g, N.mono, rfl⟩ a b ha hb ha' hb' h
  simpa only [gap, values, one_mul, Tensor.dist] using e

end TermModel
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Completing a spectral placement

Pairwise distances of formal terms are independent of the finite model.
Use larger finite models to prove the triangle and comparison inequalities
for these distances, and pass to metric completion.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.TermModel
open Spectral UniformSpace

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  {f : Tensor K S →+* ℝ}

open Classical in
def length (hf : Monotone f) (a b : Term S) : ℝ :=
  let M := (exists_model hf {a, b}).choose
  Tensor.dist M.g (M.point a) (M.point b)

theorem length_eq (hf : Monotone f) (M : TermModel f) {a b : Term S}
    (ha : M.Valid a) (hb : M.Valid b) : length hf a b = Tensor.dist M.g (M.point a) (M.point b) := by
  classical
  have h := (exists_model hf {a, b}).choose_spec
  exact same_distance _ M (h a (by simp)) (h b (by simp)) ha hb

abbrev termMetric (hf : Monotone f) (d : ℝ) (hd : 0 ≤ d) : PseudoMetricSpace (Term S) where
  dist a b := d * length hf a b
  dist_self a := by
    classical
    obtain ⟨M, hM⟩ := exists_model hf {a}
    have ha := hM a (by simp)
    rw [length_eq hf M ha ha, Tensor.dist_self, mul_zero]
  dist_comm a b := by
    classical
    obtain ⟨M, hM⟩ := exists_model hf {a, b}
    have ha := hM a (by simp)
    have hb := hM b (by simp)
    rw [length_eq hf M ha hb, length_eq hf M hb ha, Tensor.dist_comm]
  dist_triangle a b c := by
    classical
    obtain ⟨M, hM⟩ := exists_model hf {a, b, c}
    have ha := hM a (by simp)
    have hb := hM b (by simp)
    have hc := hM c (by simp)
    rw [length_eq hf M ha hb, length_eq hf M hb hc, length_eq hf M ha hc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (Tensor.dist_triangle _ M.mono _ _ _) hd

theorem complete (hc : SpectralComparison K) (hf : Monotone f) (d : ℝ) (hd : 0 ≤ d) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (p : Term S → Y),
      Comparison Y ∧ DenseRange p ∧
        ∀ (M : TermModel f) (a b), M.Valid a → M.Valid b →
          dist (p a) (p b) = d * Tensor.dist M.g (M.point a) (M.point b) := by
  classical
  let _ := termMetric hf d hd
  have e (M : TermModel f) (a b : Term S) (ha : M.Valid a) (hb : M.Valid b) :
      dist a b = d * Tensor.dist M.g (M.point a) (M.point b) :=
    congrArg (d * ·) (length_eq hf M ha hb)
  have hs (u : Fraction) (a b : Term S) : Along u a b (.seg u a b) := by
    intro z
    obtain ⟨M, hM⟩ := exists_model hf {Term.seg u a b, z}
    have hw := hM (.seg u a b) (by simp)
    have hz := hM z (by simp)
    obtain ⟨ha, hb, hh⟩ := (M.valid_iff u a b).mp hw
    have H := hc _ M.g M.mono _ _ _ u hh (M.point z)
    rw [e M _ _ hw hz, e M _ _ ha hz, e M _ _ hb hz, e M _ _ ha hb]
    linarith only [mul_le_mul_of_nonneg_left H (sq_nonneg d)]
  have cmp : Comparison (Completion (Term S)) := by
    intro a b t ht ht'
    have h := completion_along (hs ⟨t, ht, ht'⟩) a b
    exact ⟨_, h.start, h⟩
  exact ⟨_, inferInstance, inferInstance, Completion.coe', cmp, Completion.denseRange_coe,
    fun M a b ha hb => (Completion.dist_eq a b).trans (e M a b ha hb)⟩

end OAI.LinearAlgebra.MatrixExponent.Routing.TermModel
end

/-!
# Finite prices on geodesic terms

These constructions precede squared-distance comparison and metric
completion. In particular they can be used to establish comparison.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.TermModel
open Spectral

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  {f : Tensor K S →+* ℝ} (hf : Monotone f)

theorem length_mark (a b : S) :
    length hf (.mark a) (.mark b) = Tensor.dist f a b :=
  length_eq hf (start hf) trivial trivial

theorem length_seg (u : Fraction) (a b : Term S) :
    length hf a (.seg u a b) = u.val * length hf a b ∧
    length hf (.seg u a b) b = (1 - u.val) * length hf a b := by
  classical
  obtain ⟨M, hM⟩ := exists_model hf {Term.seg u a b}
  have hz := hM (.seg u a b) (by simp)
  obtain ⟨ha, hb, h⟩ := (M.valid_iff u a b).mp hz
  rw [length_eq hf M ha hz, length_eq hf M hz hb, length_eq hf M ha hb]
  exact h

theorem length_ordinary (B : Type) [Fintype B] [DecidableEq B] [Nonempty B]
    (z : B → Term S) (D : ℝ) (_hD : 0 < D) (h : ∀ i j, length hf (z i) (z j) ≤ D) :
    ∃ P : Tensor K B → ℝ, (P = 0 ∨ P ∈ Tensor.ordinary K B (D * Fintype.card B)) ∧
      ∀ i j, P (Tensor.wire K i j 2) = length hf (z i) (z j) := by
  classical
  obtain ⟨M, hM⟩ := exists_model hf (Finset.univ.image z)
  have hv (i : B) := hM (z i) (Finset.mem_image_of_mem z (Finset.mem_univ i))
  have hd (i j : B) := length_eq hf M (hv i) (hv j)
  rcases subsingleton_or_nontrivial B with hh | hh
  · refine ⟨0, .inl rfl, fun i j => ?_⟩
    rw [hd, Subsingleton.elim i j, Tensor.dist_self]
    rfl
  · let Q := Tensor.values 1 M.g
    let x := M.point ∘ z
    have hQ : Q ∈ Tensor.ordinary K M.Site 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, M.g, M.mono, rfl⟩
    have hw (i j) : Q (Tensor.wire K (x i) (x j) 2) = length hf (z i) (z j) := by
      rw [hd]
      exact one_mul _
    refine ⟨Q ∘ Tensor.place x, .inr (Tensor.ordinary_restrict hQ x fun i j => (hw i j).le.trans (h i j)),
      fun i j => ?_⟩
    rw [Function.comp_apply, Tensor.place_wire, hw]

end OAI.LinearAlgebra.MatrixExponent.Routing.TermModel
end

/-!
# Rescaled limits of spectral wire metrics

Take the ultralimit on sequences of bounded rescaled displacement.
Distance zero need not be quotiented out for wire tests or segments.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.WireModels
open Filter Topology

theorem zoom {K X Y : Type} [Field K] [PseudoMetricSpace Y] (h : WireModels K Y)
    (s : Segments Y) (o : Y) (f : ℕ → X → Y)
    (hb : ∀ x, ∃ D : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * dist (f n x) o ≤ D) (v : Ultrafilter ℕ) :
    ∃ (Z : Type) (_ : PseudoMetricSpace Z) (g : X → Z),
      WireModels K Z ∧ Segments Z ∧ ∀ a b, Tendsto
        (fun n : ℕ => ((n : ℝ) + 1) * dist (f n a) (f n b)) (v : Filter ℕ) (𝓝 (dist (g a) (g b))) := by
  let Z := {z : ℕ → Y // ∃ D : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * dist (z n) o ≤ D}
  let q (x y : Z) (n : ℕ) := ((n : ℝ) + 1) * dist (x.val n) (y.val n)
  have pos (n : ℕ) : 0 ≤ (n : ℝ) + 1 := by positivity
  have lim (x y : Z) : ∃ d : ℝ, Tendsto (q x y) (v : Filter ℕ) (𝓝 d) := by
    obtain ⟨A, hA⟩ := x.property
    obtain ⟨B, hB⟩ := y.property
    have hh (n : ℕ) : q x y n ∈ Set.Icc 0 (A + B) := by
      refine ⟨mul_nonneg (pos n) dist_nonneg, ?_⟩
      exact (mul_le_mul_of_nonneg_left (dist_triangle_right _ _ o) (pos n)).trans
        ((mul_add _ _ _).le.trans (add_le_add (hA n) (hB n)))
    obtain ⟨d, _, hd⟩ := isCompact_Icc.ultrafilter_le_nhds' (v.map (q x y))
      (Filter.mem_map.mpr (Eventually.of_forall hh))
    exact ⟨d, hd⟩
  choose d hd using lim
  let _ : PseudoMetricSpace Z :=
    { dist := d
      dist_self := fun x => tendsto_nhds_unique (hd x x) (by simp [q])
      dist_comm := fun x y => tendsto_nhds_unique (hd x y)
        ((hd y x).congr' (Eventually.of_forall fun n => by simp [q, dist_comm]))
      dist_triangle := fun x y z => le_of_tendsto_of_tendsto (hd x z) ((hd x y).add (hd y z))
        (Eventually.of_forall fun n =>
          (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (pos n)).trans_eq (mul_add _ _ _)) }
  let g (x : X) : Z := ⟨fun n => f n x, hb x⟩
  refine ⟨Z, inferInstance, g, h.limit v (fun n z => z.val n) hd, ?_, fun a b => hd (g a) (g b)⟩
  intro t x y
  choose m hm using fun n => s t (x.val n) (y.val n)
  obtain ⟨A, hA⟩ := x.property
  obtain ⟨B, hB⟩ := y.property
  have hm' (n : ℕ) : ((n : ℝ) + 1) * dist (m n) o ≤ (1 - t.val) * A + t.val * B := by
    have e := h.busemann t _ _ _ _ _ _ (hm n) (Divides.same t o)
    linarith only [mul_le_mul_of_nonneg_left e (pos n),
      mul_le_mul_of_nonneg_left (hA n) (sub_nonneg.mpr t.2.2), mul_le_mul_of_nonneg_left (hB n) t.2.1]
  let z : Z := ⟨m, _, hm'⟩
  have aux (a b : Z) (u : ℝ) (hh : ∀ n, dist (a.val n) (b.val n) = u * dist (x.val n) (y.val n)) :
      dist a b = u * dist x y := by
    refine tendsto_nhds_unique (hd a b) ((tendsto_const_nhds.mul (hd x y)).congr' ?_)
    exact Eventually.of_forall fun n => by unfold q; rw [hh, mul_left_comm]
  exact ⟨z, aux x z _ (fun n => (hm n).1), aux z y _ (fun n => (hm n).2)⟩

end OAI.LinearAlgebra.MatrixExponent.Routing.WireModels
end


