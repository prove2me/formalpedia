-- Prove2me | Definitions.hex_1c.hex_60.Def_SQChunk034
-- name    : SQChunk034
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:18:56.63733+00:00
-- url     : https://prove2.me/theorems/1c6020a9-52c0-5f08-9675-55322c1be130
-- title:
--   SQ chunk 034
-- statement:
--   SQChunk034 after SQ033. Predecessor SQ033 job 79a19b8f PUBLISHED theorem dfa8c453-cd55-5793-89fc-cfe6580f68ad this run (PENDING run109); next staged handoffs/squareexp chunk_34, cont-4 e8d3fb4e; metadata STAGED-READY sandbox lake build OK; L1 import Definitions.Def_SQChunk010 ... L8 Def_SQChunk033 (gate verified); 0 bans; stripped name SQChunk034.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/squareexp/chunk_34.lean (gate run110).

import Definitions.hex_30.hex_5d.Def_SQChunk010
import Definitions.hex_89.hex_ed.Def_SQChunk011
import Definitions.hex_58.hex_bb.Def_SQChunk018
import Definitions.hex_41.hex_12.Def_SQChunk029
import Definitions.hex_4d.hex_e1.Def_SQChunk030
import Definitions.hex_14.hex_8f.Def_SQChunk031
import Definitions.hex_e6.hex_bf.Def_SQChunk032
import Definitions.hex_df.hex_a8.Def_SQChunk033
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Character.DotsPower -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

noncomputable section

/-!
# Character exponents of the auxiliary pairings

The power laws follow from the actual coordinate restrictions and product
identities. Their exponents are constructed here, rather than supplied as
assumptions about a character.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass.Character

theorem exists_dotX_power (f : Character) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      ∀ n : ℕ, 1 ≤ n → f.dotXValue n = (n : ℝ) ^ p := by
  apply TensorSpectrum.exists_power_of_monotone_multiplicative f.dotXValue
  · intro m n hm hn
    exact f.dotXValue_mul m n
  · intro m n hm hmn
    exact f.dotXValue_mono hmn
  · intro n hn
    exact ⟨f.one_le_dotXValue (Nat.lt_of_lt_of_le Nat.zero_lt_one hn),
      f.dotXValue_le n⟩

theorem exists_dotY_power (f : Character) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      ∀ n : ℕ, 1 ≤ n → f.dotYValue n = (n : ℝ) ^ p := by
  apply TensorSpectrum.exists_power_of_monotone_multiplicative f.dotYValue
  · intro m n hm hn
    exact f.dotYValue_mul m n
  · intro m n hm hmn
    exact f.dotYValue_mono hmn
  · intro n hn
    exact ⟨f.one_le_dotYValue (Nat.lt_of_lt_of_le Nat.zero_lt_one hn),
      f.dotYValue_le n⟩

theorem exists_dotZ_power (f : Character) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      ∀ n : ℕ, 1 ≤ n → f.dotZValue n = (n : ℝ) ^ p := by
  apply TensorSpectrum.exists_power_of_monotone_multiplicative f.dotZValue
  · intro m n hm hn
    exact f.dotZValue_mul m n
  · intro m n hm hmn
    exact f.dotZValue_mono hmn
  · intro n hn
    exact ⟨f.one_le_dotZValue (Nat.lt_of_lt_of_le Nat.zero_lt_one hn),
      f.dotZValue_le n⟩

noncomputable def pX (f : Character) : ℝ := Classical.choose f.exists_dotX_power
noncomputable def pY (f : Character) : ℝ := Classical.choose f.exists_dotY_power
noncomputable def pZ (f : Character) : ℝ := Classical.choose f.exists_dotZ_power

theorem pX_nonneg (f : Character) : 0 ≤ f.pX :=
  (Classical.choose_spec f.exists_dotX_power).1

theorem pY_nonneg (f : Character) : 0 ≤ f.pY :=
  (Classical.choose_spec f.exists_dotY_power).1

theorem pZ_nonneg (f : Character) : 0 ≤ f.pZ :=
  (Classical.choose_spec f.exists_dotZ_power).1

theorem pX_le_one (f : Character) : f.pX ≤ 1 :=
  (Classical.choose_spec f.exists_dotX_power).2.1

theorem pY_le_one (f : Character) : f.pY ≤ 1 :=
  (Classical.choose_spec f.exists_dotY_power).2.1

theorem pZ_le_one (f : Character) : f.pZ ≤ 1 :=
  (Classical.choose_spec f.exists_dotZ_power).2.1

theorem dotXValue_eq_rpow (f : Character) (n : ℕ) (hn : 1 ≤ n) :
    f.dotXValue n = (n : ℝ) ^ f.pX :=
  (Classical.choose_spec f.exists_dotX_power).2.2 n hn

theorem dotYValue_eq_rpow (f : Character) (n : ℕ) (hn : 1 ≤ n) :
    f.dotYValue n = (n : ℝ) ^ f.pY :=
  (Classical.choose_spec f.exists_dotY_power).2.2 n hn

theorem dotZValue_eq_rpow (f : Character) (n : ℕ) (hn : 1 ≤ n) :
    f.dotZValue n = (n : ℝ) ^ f.pZ :=
  (Classical.choose_spec f.exists_dotZ_power).2.2 n hn

theorem square_value_eq_rpow (f : Character) (n : ℕ) (hn : 1 ≤ n) :
    (f (square n) : ℝ) = (n : ℝ) ^ (f.pX + f.pY + f.pZ) := by
  have hnR : 0 < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [← f.dotValues_product n, f.dotXValue_eq_rpow n hn,
    f.dotYValue_eq_rpow n hn, f.dotZValue_eq_rpow n hn,
    ← Real.rpow_add hnR, ← Real.rpow_add hnR]

theorem sum_exponents_nonneg (f : Character) : 0 ≤ f.pX + f.pY + f.pZ :=
  add_nonneg (add_nonneg f.pX_nonneg f.pY_nonneg) f.pZ_nonneg

theorem sum_exponents_le_three (f : Character) : f.pX + f.pY + f.pZ ≤ 3 := by
  have hx := f.pX_le_one
  have hy := f.pY_le_one
  have hz := f.pZ_le_one
  linarith

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass.Character

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Character.PermutationPowers -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

/-!
# The exponents of the six permuted characters

The exponent identities below follow from evaluating the actual pairings at
dimension two. In particular, they do not depend on how the power-law witnesses
were chosen. Polynomial multiplication with one scalar input is identified
with the corresponding actual pairing by explicit coordinate equivalences.
-/

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass

/-- Scalar polynomial input and full output give the first-leg pairing,
including the empty second input case. -/
theorem polynomialTensor_one_left_class (n : ℕ) :
    ofTensor (polynomialTensor 1 n) = dotX n := by
  let u : Fin 1 ≃ Unit := Equiv.ofUnique _ _
  let e : Fin (1 + n - 1) ≃ Fin n := finCongr (by omega)
  have h : polynomialTensor 1 n =
      Tensor.pullback u (Equiv.refl _) e (CoefficientTensor.dotXCoeff n) := by
    funext i j k
    simp [Tensor.pullback, CoefficientTensor.dotXCoeff,
      Fin.ext_iff, e]
  change ofTensor (polynomialTensor 1 n) = ofTensor (CoefficientTensor.dotXCoeff n)
  rw [h]
  exact ofTensor_pullback_equiv _ _ _ _

namespace Character

private theorem rpow_two_injective {p q : ℝ}
    (h : (2 : ℝ) ^ p = (2 : ℝ) ^ q) : p = q := by
  have hlog := congrArg Real.log h
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
  have hpos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  nlinarith

theorem permuted_dotXValue (f : Character) (i : Fin 6) (n : ℕ) :
    (f.permuted i).dotXValue n =
      ![f.dotXValue n, f.dotYValue n, f.dotXValue n,
        f.dotYValue n, f.dotZValue n, f.dotZValue n] i := by
  unfold dotXValue
  rw [f.permuted_dotX]
  fin_cases i <;> rfl

/-- The first-leg exponents of the six actual characters, with their
multiplicities. Uniqueness is forced by the value at dimension two. -/
theorem permuted_pX (f : Character) (i : Fin 6) :
    (f.permuted i).pX = ![f.pX, f.pY, f.pX, f.pY, f.pZ, f.pZ] i := by
  apply rpow_two_injective
  have hvalue := (f.permuted i).dotXValue_eq_rpow 2 (by norm_num)
  simp only [Nat.cast_ofNat] at hvalue
  rw [← hvalue, permuted_dotXValue]
  simp only [f.dotXValue_eq_rpow 2 (by norm_num),
    f.dotYValue_eq_rpow 2 (by norm_num), f.dotZValue_eq_rpow 2 (by norm_num),
    Nat.cast_ofNat]
  fin_cases i <;> rfl

theorem sum_permuted_pX (f : Character) :
    (∑ i : Fin 6, (f.permuted i).pX) = 2 * (f.pX + f.pY + f.pZ) := by
  simp [permuted_pX, Fin.sum_univ_succ]
  ring

/-- The average of the character's three pairing exponents. -/
def meanExponent (f : Character) : ℝ := (f.pX + f.pY + f.pZ) / 3

theorem meanExponent_nonneg (f : Character) : 0 ≤ f.meanExponent :=
  div_nonneg f.sum_exponents_nonneg (by norm_num)

theorem meanExponent_le_one (f : Character) : f.meanExponent ≤ 1 := by
  unfold meanExponent
  linarith [f.sum_exponents_le_three]

theorem sum_exponents_eq_three_meanExponent (f : Character) :
    f.pX + f.pY + f.pZ = 3 * f.meanExponent := by
  unfold meanExponent
  ring

theorem sum_permuted_pX_eq_six_meanExponent (f : Character) :
    (∑ i : Fin 6, (f.permuted i).pX) = 6 * f.meanExponent := by
  rw [sum_permuted_pX]
  unfold meanExponent
  ring

/-- A permutation cannot change the sum of the three exponents, since it
preserves the square matrix multiplication tensor at every dimension. -/
theorem sum_exponents_permuted (f : Character) (i : Fin 6) :
    (f.permuted i).pX + (f.permuted i).pY + (f.permuted i).pZ =
      f.pX + f.pY + f.pZ := by
  apply rpow_two_injective
  have hleft := (f.permuted i).square_value_eq_rpow 2 (by norm_num)
  have hright := f.square_value_eq_rpow 2 (by norm_num)
  simp only [Nat.cast_ofNat] at hleft hright
  rw [← hleft, ← hright, f.permuted_square]

@[simp] theorem meanExponent_permuted (f : Character) (i : Fin 6) :
    (f.permuted i).meanExponent = f.meanExponent := by
  unfold meanExponent
  rw [sum_exponents_permuted]

theorem permuted_polynomialTensor_one_left_value
    (f : Character) (i : Fin 6) (n : ℕ) (hn : 1 ≤ n) :
    (f.permuted i (ofTensor (polynomialTensor 1 n)) : ℝ) =
      (n : ℝ) ^ (f.permuted i).pX := by
  rw [polynomialTensor_one_left_class]
  exact (f.permuted i).dotXValue_eq_rpow n hn

/-- The six boundary values are the powers with exponents
`pX, pY, pX, pY, pZ, pZ`. -/
theorem permuted_polynomialTensor_one_left_vector
    (f : Character) (i : Fin 6) (n : ℕ) (hn : 1 ≤ n) :
    (f.permuted i (ofTensor (polynomialTensor 1 n)) : ℝ) =
      (n : ℝ) ^ (![f.pX, f.pY, f.pX, f.pY, f.pZ, f.pZ] i) := by
  rw [permuted_polynomialTensor_one_left_value f i n hn, permuted_pX]

theorem permuted_polynomialTensor_one_right_value
    (f : Character) (i : Fin 6) (n : ℕ) (hn : 1 ≤ n) :
    (f.permuted i (ofTensor (polynomialTensor n 1)) : ℝ) =
      (n : ℝ) ^ (f.permuted (permuteSwapXY i)).pX := by
  rw [← swapXY_polynomialTensor 1 n, f.permuted_swapXY]
  exact f.permuted_polynomialTensor_one_left_value (permuteSwapXY i) n hn

end Character
end OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Character.PolynomialDegeneration -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

/-!
# Character bounds from the two explicit polynomial families

Both inequalities use the actual finite-degree restriction witnesses.  In
the determinant case the two-dimensional pairing is explicitly charged.
-/

noncomputable section

open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass

theorem binaryDotTensor_class : ofTensor binaryDotTensor = dotX 2 := by
  have heq : Tensor.pullback (Equiv.refl Unit) finTwoEquiv finTwoEquiv
      binaryDotTensor = CoefficientTensor.dotXCoeff 2 := by
    funext x y z
    simp [Tensor.pullback, binaryDotTensor, CoefficientTensor.dotXCoeff]
  change ofTensor binaryDotTensor = ofTensor (CoefficientTensor.dotXCoeff 2)
  rw [← heq]
  exact (ofTensor_pullback_equiv _ _ _ _).symm

theorem Character.determinant_graded_le (f : Character) (a b : ℕ) :
    (f (ofTensor (determinantGradedTensor a b)) : ℝ) ≤
      (2 : ℝ) ^ f.pX * (f (ofTensor (polynomialTensor (a + 1) (b + 2))) : ℝ) := by
  have h := f.polynomial_constant_le
    (Tensor.product (polynomialTensor (a + 1) (b + 2)) binaryDotTensor)
    (determinantGradedTensor a b) (determinantPolynomialFamily a b) 1
    (fun i y z => congrFun (congrFun (congrFun
      (determinantPolynomialFamily_coeff_zero a b) i) y) z)
    (determinantPolynomialFamily_degree_le a b)
    (fun t ht => determinantPolynomialFamily_eval_mem_restrictionOrbit a b ht)
  rw [← ofTensor_mul, Character.map_mul, binaryDotTensor_class] at h
  have hr : (f (ofTensor (determinantGradedTensor a b)) : ℝ) ≤
      (f (ofTensor (polynomialTensor (a + 1) (b + 2))) : ℝ) * f.dotXValue 2 := by
    exact_mod_cast h
  rw [f.dotXValue_eq_rpow 2 (by decide), mul_comm] at hr
  exact hr

theorem Character.tripling_graded_le (f : Character) (a h : ℕ)
    (ha : 1 ≤ a) (hh : 1 ≤ h) :
    (f (ofTensor (triplingSectorTensor a h)) : ℝ) ≤
      (f (ofTensor (polynomialTensor a (3 * h + a - 1))) : ℝ) := by
  have hbound := f.polynomial_constant_le
    (polynomialTensor a (triplingWidth a h)) (triplingSectorTensor a h)
    (triplingPolynomialFamily a h ha hh) 1
    (triplingPolynomialFamily_coeff_zero a h ha hh)
    (triplingPolynomialFamily_degree_le a h ha hh)
    (fun t ht => triplingPolynomialFamily_eval_mem_restrictionOrbit a h ha hh ht)
  exact_mod_cast hbound

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Spectral.Transport -/
section
/-!
# Exterior creation and contraction

Use the signed subset basis. Index a degree by its cardinality plus
one, so degree zero has a predecessor with empty basis. Maximizing
the weighted dimension bounds both neighboring dimensions at once.
-/

open Finset

namespace OAI.LinearAlgebra.MatrixExponent.Spectral

private def level (q l : ℕ) : Finset (Finset (Fin q)) :=
  univ.filter (fun x => x.card + 1 = l)

private theorem optimal_level (q : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ l : ℕ, 0 < (level q l).card ∧
      ((level q (l + 1)).card : ℝ) ≤ (level q l).card * r ∧
      ((level q (l - 1)).card : ℝ) * r ≤ (level q l).card := by
  let score (l : ℕ) := ((level q l).card : ℝ) / r ^ l
  obtain ⟨l, _, hmax⟩ := (range (q + 3)).exists_max_image score (by simp)
  have hl : 0 < (level q l).card := by
    have h1 : 0 < (level q 1).card := card_pos.mpr ⟨∅, by simp [level]⟩
    have hs : 0 < score 1 := div_pos (Nat.cast_pos.mpr h1) (pow_pos hr _)
    exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right (pow_pos hr l)).mp
      (hs.trans_le (hmax 1 (by simp))))
  obtain ⟨x, hx⟩ := card_pos.mp hl
  have hx' := (mem_filter.mp hx).2
  have hq : x.card ≤ q := by simpa using card_le_univ x
  refine ⟨l, hl, ?_, ?_⟩
  · have h := (div_le_div_iff₀ (pow_pos hr _) (pow_pos hr _)).mp
      (hmax (l + 1) (mem_range.mpr (by omega)))
    apply (mul_le_mul_iff_left₀ (pow_pos hr l)).mp
    simpa only [pow_succ', ← mul_assoc] using h
  · have h := (div_le_div_iff₀ (pow_pos hr _) (pow_pos hr _)).mp
      (hmax (l - 1) (mem_range.mpr (by omega)))
    have heq : r ^ l = r * r ^ (l - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    apply (mul_le_mul_iff_left₀ (pow_pos hr (l - 1))).mp
    simpa only [heq, ← mul_assoc] using h

variable {q : ℕ} (K : Type) [Field K]

private def sign (i : Fin q) (x : Finset (Fin q)) : K :=
  (-1) ^ (x.filter (· < i)).card

private theorem sign_sq (i : Fin q) (x : Finset (Fin q)) :
    sign K i x * sign K i x = 1 := by
  simp [sign, ← mul_pow]

private theorem sign_insert {i j : Fin q} {x : Finset (Fin q)} (hj : j ∉ x) :
    sign K i (insert j x) = if j < i then -sign K i x else sign K i x := by
  have h : j ∉ x.filter (· < i) := fun hj' => hj (mem_filter.mp hj').1
  by_cases e : j < i <;> simp [sign, filter_insert, e, h, pow_succ]

private theorem sign_erase {i j : Fin q} {x : Finset (Fin q)} (hj : j ∈ x) :
    sign K i (x.erase j) = if j < i then -sign K i x else sign K i x := by
  have h := sign_insert K (i := i) (j := j) (x := x.erase j) (by simp)
  rw [insert_erase hj] at h
  by_cases e : j < i <;> simp [e, h]

private def create (i : Fin q) (x y : Finset (Fin q)) : K :=
  if i ∈ x then 0 else if insert i x = y then sign K i x else 0

private def contract (i : Fin q) (x y : Finset (Fin q)) : K :=
  if i ∈ x then if x.erase i = y then sign K i x else 0 else 0

private theorem anticommutator {l : ℕ} (i j : Fin q) (x y : Finset (Fin q)) (hx : x ∈ level q l) :
    (∑ z ∈ level q (l + 1), create K i x z * contract K j z y) +
    (∑ z ∈ level q (l - 1), contract K j x z * create K i z y) =
    if i = j ∧ x = y then 1 else 0 := by
  have hx' := (mem_filter.mp hx).2
  have hu : (∑ z ∈ level q (l + 1), create K i x z * contract K j z y) =
      if i ∈ x then 0 else sign K i x * contract K j (insert i x) y := by
    by_cases hi : i ∈ x
    · simp [create, hi]
    · have ht : insert i x ∈ level q (l + 1) := by simp [level, hi, hx']
      simp [create, hi, ite_mul, ht]
  have hd : (∑ z ∈ level q (l - 1), contract K j x z * create K i z y) =
      if j ∈ x then sign K j x * create K i (x.erase j) y else 0 := by
    by_cases hj : j ∈ x
    · have ht : x.erase j ∈ level q (l - 1) := by
        have := card_erase_add_one hj
        exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      simp [contract, hj, ite_mul, ht]
    · simp [contract, hj]
  rw [hu, hd]
  by_cases he : i = j
  · subst j
    by_cases hi : i ∈ x
    · simp [hi, create, insert_erase hi, sign_erase K hi, mul_ite, sign_sq]
    · simp [hi, contract, sign_insert K hi, mul_ite, sign_sq]
  · by_cases hi : i ∈ x
    · simp [hi, he, create]
    by_cases hj : j ∈ x
    · rw [if_neg hi, if_pos hj]
      simp only [contract, create, mem_erase, mem_insert, hj, hi, or_true, and_false,
        ite_false, ite_true, erase_insert_of_ne he, sign_insert K hi, sign_erase K hj,
        he, false_and]
      by_cases ht : insert i (x.erase j) = y
      · rcases lt_or_gt_of_ne he with h | h <;> simp [ht, h, h.not_gt, mul_comm]
      · simp [ht]
    · simp [hi, hj, he, Ne.symm he, contract]

private noncomputable def entry (s : Finset (Finset (Fin q))) (i : Fin s.card) : Finset (Fin q) :=
  (s.equivFin.symm i).val

private theorem sum_entry (s : Finset (Finset (Fin q))) (f : Finset (Fin q) → K) :
    (∑ i, f (entry s i)) = ∑ x ∈ s, f x :=
  (s.equivFin.symm.sum_comp (fun x => f x.val)).trans (sum_coe_sort s f)

/-- The two orders of creation and contraction sum to the identity
for equal labels and to zero for unequal labels, in every characteristic. -/
theorem exterior (q : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ H P M : ℕ, 0 < H ∧ (P : ℝ) ≤ H * r ∧ (M : ℝ) * r ≤ H ∧
    ∃ (L : Fin q → Fin H → Fin P → K) (D : Fin q → Fin P → Fin H → K)
      (A : Fin q → Fin H → Fin M → K) (B : Fin q → Fin M → Fin H → K),
      ∀ i j x y, (∑ z, L i x z * D j z y) + (∑ z, A j x z * B i z y) =
        if i = j ∧ x = y then 1 else 0 := by
  obtain ⟨l, hH, hP, hM⟩ := optimal_level q r hr
  let H := level q l
  let P := level q (l + 1)
  let M := level q (l - 1)
  refine ⟨H.card, P.card, M.card, hH, hP, hM,
    fun i x z => create K i (entry H x) (entry P z),
    fun j z y => contract K j (entry P z) (entry H y),
    fun j x z => contract K j (entry H x) (entry M z),
    fun i z y => create K i (entry M z) (entry H y), ?_⟩
  intro i j x y
  have he : Function.Injective (entry H) := Subtype.val_injective.comp H.equivFin.symm.injective
  rw [sum_entry K P (fun z => create K i (entry H x) z * contract K j z (entry H y)),
      sum_entry K M (fun z => contract K j (entry H x) z * create K i z (entry H y))]
  simpa only [he.eq_iff] using
    anticommutator K i j (entry H x) (entry H y) (H.equivFin.symm x).property

end OAI.LinearAlgebra.MatrixExponent.Spectral
end

/-! # Joining shared labels by local equality tests -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

open Raw (port)
variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S]

theorem shared_subset {U V : Finset S} (h : U ⊆ V) (n : ℕ) :
    shared K U n ≤ shared K V n := by
  let L (s : S) (x y : Fin n) := if x = port U s y then (1 : K) else 0
  refine ⟨L, fun x => ?_⟩
  change S → Fin n at x
  change (∑ i : Fin n, ∏ s, if x s = port U s i then (1 : K) else 0) =
    ∑ i : Fin n, ∏ s, ∑ y, L s (x s) y * if y = port V s i then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, L]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro s _
  by_cases hs : s ∈ U
  · simp [port, hs, h hs]
  · simp [port, hs]

theorem shared_join {U V : Finset S} {c : S} (hu : c ∈ U) (hv : c ∈ V) (n : ℕ) :
    shared K (U ∪ V) n ≤ shared K U n * shared K V n := by
  let L (s : S) (x : Fin n) (y : Fin n × Fin n) :=
    if (s = c → y.1 = y.2) ∧ x = (if s ∈ U then y.1 else y.2) then (1 : K) else 0
  refine ⟨L, fun x => ?_⟩
  change S → Fin n at x
  change (∑ i : Fin n, ∏ s, if x s = port (U ∪ V) s i then (1 : K) else 0) =
    ∑ ij : Fin n × Fin n, ∏ s, ∑ y, L s (x s) y *
      ((if y.1 = port U s ij.1 then 1 else 0) * (if y.2 = port V s ij.2 then 1 else 0))
  simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single i]
  · apply Finset.prod_congr rfl
    intro s _
    by_cases e : s = c
    · subst s
      simp [L, port, hu, hv]
    · by_cases hs : s ∈ U <;> simp [L, port, hs, e]
  · intro j hj
    apply Finset.prod_eq_zero (Finset.mem_univ c)
    simp [L, port, hu, hv, hj.symm]

theorem wire_triangle (a b c : S) (n : ℕ) :
    wire K a c n ≤ wire K a b n * wire K b c n :=
  (shared_subset K (by simp [Finset.insert_subset_iff]) n).trans
    (shared_join K (c := b) (U := {a, b}) (V := {b, c}) (by simp) (by simp) n)

theorem wire_self (a : S) {n : ℕ} (hn : 0 < n) : wire K a a n = 1 := by
  apply le_antisymm _ (one_le_wire K a a hn)
  let L (s : S) (x : Fin n) (_ : Unit) :=
    if s = a ∨ x.val = 0 then (1 : K) else 0
  refine ⟨L, fun x => ?_⟩
  change S → Fin n at x
  change (∑ i : Fin n, ∏ s, if x s = port {a, a} s i then (1 : K) else 0) =
    ∑ _ : Unit, ∏ s, ∑ j : Unit, L s (x s) j * 1
  rw [Fintype.sum_eq_single (x a)]
  · simp only [Fintype.sum_unique, mul_one]
    apply Finset.prod_congr rfl
    intro s _
    by_cases hs : s = a <;> simp [L, port, hs, Fin.ext_iff]
  · intro i hi
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [port, hi.symm]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-!
# Restriction using shared indices

Each assignment of shared indices exposes a label at each site. Local
maps may read the label, select an input coordinate and apply a scalar.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
open Classical

variable {K S X Y I J L M : Type} [Field K] [Fintype S] [Nonempty S]
  [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]

def array (f : (S → X) → K) : Tensor K S := ofRaw (Raw.ofTable (fun _ => X) f)

def signals (K : Type) [Field K] (e : S → I → L) : Tensor K S :=
  ofRaw ⟨fun _ => L, I, fun i s x => if x = e s i then 1 else 0⟩

omit [Nonempty S] in
theorem signals_wire [DecidableEq S] (a b : S) (n : ℕ) :
    signals K (Raw.port (n := n) {a, b}) = wire K a b n := rfl

omit [Nonempty S] in
theorem signals_mul (e : S → I → L) (f : S → J → M) :
    signals K (fun s (i : I × J) => (e s i.1, f s i.2)) = signals K e * signals K f := by
  apply ofRaw_eq
  refine Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s x => ?_
  change I × J at i
  change L × M at x
  change (if x = (e s i.1, f s i.2) then (1 : K) else 0) =
    (if x.1 = e s i.1 then 1 else 0) * (if x.2 = f s i.2 then 1 else 0)
  simp only [Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul]

theorem use_signals (A : (S → X) → K) (B : (S → Y) → K) (e : S → I → L)
    (v : S → Y → L → K) (g : S → Y → L → X)
    (h : ∀ y, B y = ∑ i, (∏ s, v s (y s) (e s i)) * A (fun s => g s (y s) (e s i))) :
    array B ≤ array A * signals K e := by
  let P := Raw.ofTable (fun _ => X) A
  let Q := Raw.ofTable (fun _ => Y) B
  let f (s : S) (y : Y) (p : X × L) := if p.1 = g s y p.2 then v s y p.2 else 0
  refine ⟨f, fun y => ?_⟩
  change S → Y at y
  change Q.coeff y = ∑ t : P.term × I, ∏ s, ∑ p : X × L, f s (y s) p *
    (P.factor t.1 s p.1 * if p.2 = e s t.2 then 1 else 0)
  rw [show Q.coeff y = B y from Raw.coeff_ofTable _ _ _, h]
  simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, f, ite_mul, zero_mul, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  congr 1
  exact (Raw.coeff_ofTable _ A _).symm

theorem array_pullback (A : (S → X) → K) (B : (S → Y) → K) (g : S → Y → X)
    (h : ∀ y, B y = A (fun s => g s (y s))) : array B ≤ array A := by
  apply Raw.Restricts.pullback g
  intro y
  exact (Raw.coeff_ofTable _ B _).trans ((h y).trans (Raw.coeff_ofTable _ A _).symm)

theorem array_mul (A : (S → X) → K) (B : (S → Y) → K) :
    array (fun y : S → X × Y => A (fun s => (y s).1) * B (fun s => (y s).2)) =
      array A * array B := by
  apply ofRaw_eq
  refine Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  rw [Raw.coeff_mul]
  change S → X × Y at x
  exact (Raw.coeff_ofTable _ _ x).trans
    (congrArg₂ (· * ·) (Raw.coeff_ofTable _ A _).symm (Raw.coeff_ofTable _ B _).symm)

theorem array_sum (A B : (S → X) → K) : array (fun y => A y + B y) ≤ array A + array B := by
  let P := Raw.ofTable (fun _ => X) A
  let Q := Raw.ofTable (fun _ => X) B
  let f (_ : S) (x : X) (y : X ⊕ X) := if Sum.elim id id y = x then (1 : K) else 0
  refine ⟨f, fun x => ?_⟩
  change S → X at x
  change (Raw.ofTable _ _).coeff x = ∑ t : P.term ⊕ Q.term, ∏ s,
    ∑ y : X ⊕ X, f s (x s) y * (P + Q).factor t s y
  simp only [Raw.coeff_ofTable, Fintype.sum_sum_type]
  change _ = (∑ t : P.term, ∏ s, ((∑ y, f s (x s) (.inl y) * P.factor t s y) +
      ∑ y, f s (x s) (.inr y) * 0)) +
    ∑ t : Q.term, ∏ s, ((∑ y, f s (x s) (.inl y) * 0) +
      ∑ y, f s (x s) (.inr y) * Q.factor t s y)
  have hf (z : X) (q : X → K) : (∑ y, (if y = z then (1 : K) else 0) * q y) = q z :=
    by simp [ite_mul]
  simp only [f, Sum.elim_inl, Sum.elim_inr, id_eq, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add]
  change _ = (∑ t : P.term, ∏ s, ∑ y : X, (if y = x s then 1 else 0) * P.factor t s y) +
    ∑ t : Q.term, ∏ s, ∑ y : X, (if y = x s then 1 else 0) * Q.factor t s y
  refine (congrArg₂ (· + ·) (Raw.coeff_ofTable _ A x).symm (Raw.coeff_ofTable _ B x).symm).trans ?_
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.prod_congr rfl <;> intro s _ <;> exact (hf (x s) _).symm

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-! # Equality of marked indices as a wire -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]

omit [DecidableEq S] [Nonempty S] in
private theorem weighted_pullback (P Q : Raw K S) (g : ∀ s, Q.leg s → P.leg s)
    (v : ∀ s, Q.leg s → K)
    (h : ∀ x, Q.coeff x = (∏ s, v s (x s)) * P.coeff (fun s => g s (x s))) :
    ofRaw Q ≤ ofRaw P := by
  classical
  refine ⟨fun s x y => if y = g s x then v s x else 0, fun x => ?_⟩
  rw [h, Raw.coeff, Finset.mul_sum]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.prod_mul_distrib]

abbrev Slot (X : Type) (q : ℕ) := X × Fin q × Fin q

/-- Inactive indices may be ignored instead of fixed to zero. -/
def link (K : Type) [Field K] (a b : S) (q : ℕ) (x : S → Slot Unit q) : K :=
  if (x a).2.1 = (x b).2.2 then 1 else 0

theorem array_link (a b : S) (q : ℕ) : array (link K a b q) = wire K a b q := by
  classical
  apply le_antisymm
  · let L (s : S) (x : Slot Unit q) (y : Fin q) : K :=
      (if s = a then if x.2.1 = y then 1 else 0 else 1) *
      (if s = b then if x.2.2 = y then 1 else 0 else 1)
    refine ⟨L, fun x => ?_⟩
    change S → Slot Unit q at x
    rw [Raw.coeff_ofTable]
    change link K a b q x = ∑ i : Fin q, ∏ s, ∑ j, L s (x s) j *
      if j = Raw.port {a, b} s i then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [L, Finset.prod_mul_distrib]
    simp [Raw.port, link, mul_ite]
  · let v (s : S) (x : Fin q) := if s = a ∨ s = b ∨ x.val = 0 then (1 : K) else 0
    apply weighted_pullback _ _ (fun _ (x : Fin q) => ((), x, x)) v
    intro x
    change S → Fin q at x
    rw [Raw.coeff_ofTable]
    change (∑ i : Fin q, ∏ s, if x s = Raw.port {a, b} s i then (1 : K) else 0) =
      (∏ s, v s (x s)) * if x a = x b then 1 else 0
    rw [Fintype.sum_eq_single (x a)]
    · by_cases e : x a = x b
      · rw [if_pos e, mul_one]
        apply Finset.prod_congr rfl
        intro s _
        by_cases ha : s = a
        · simp [Raw.port, v, ha]
        by_cases hb : s = b
        · simp [Raw.port, v, hb, e]
        simp [Raw.port, v, ha, hb, Fin.ext_iff]
      · rw [if_neg e, mul_zero]
        apply Finset.prod_eq_zero (Finset.mem_univ b)
        simp [Raw.port, Ne.symm e]
    · intro i hi
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      simp [Raw.port, hi.symm]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-!
# Splitting an array with two marked indices

The first index passes through a kernel, with two catalyst indices
held at the endpoints. The second index is unchanged. Each inequality
below is a local linear restriction, also when some sites coincide.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

abbrev Marked (K S X : Type) (q : ℕ) := (S → X) → Fin q → Fin q → K
abbrev Kernel (K : Type) (q H : ℕ) := Fin q → Fin q → Fin H → Fin H → K

variable {K S X : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S] [Fintype X]
variable {q H P : ℕ}

def placePair (T : Marked K S X q) (c j : S) (y : S → Slot X q) : K :=
  T (fun s => (y s).1) (y c).2.1 (y j).2.2

def child (T : Marked K S X q) (U : Kernel K q H) (a b : S) :
    Marked K S (Slot X H) q :=
  fun y i j => ∑ k, U i k (y a).2.1 (y b).2.2 * T (fun s => (y s).1) k j

def productKernel (L : Fin q → Fin H → Fin P → K) (D : Fin q → Fin P → Fin H → K) :
    Kernel K q H := fun i k x y => ∑ z, L i x z * D k z y

variable (T : Marked K S X q) (a b c j : S)

omit [DecidableEq S] in
theorem placePair_swap :
    array (placePair (fun y x z => T y z x) c j) = array (placePair T j c) := by
  let g (_ : S) (u : Slot X q) := (u.1, u.2.2, u.2.1)
  exact le_antisymm (array_pullback _ _ g fun _ => rfl) (array_pullback _ _ g fun _ => rfl)

omit [DecidableEq S] in
theorem child_flip (U : Kernel K q H) :
    array (placePair (child T (fun i k x y => U i k y x) a b) c j) =
      array (placePair (child T U b a) c j) := by
  let g (_ : S) (u : Slot (Slot X H) q) := ((u.1.1, u.1.2.2, u.1.2.1), u.2)
  exact le_antisymm (array_pullback _ _ g fun _ => rfl) (array_pullback _ _ g fun _ => rfl)

theorem child_sum (U V : Kernel K q H)
    (h : ∀ i k x y, U i k x y + V i k y x = if i = k ∧ x = y then 1 else 0) :
    array (placePair T c j) * wire K a b H ≤
      array (placePair (child T U a b) c j) + array (placePair (child T V b a) c j) := by
  rw [← child_flip T a b c j V, ← array_link a b H, ← array_mul]
  refine le_trans ?_ (array_sum _ _)
  let g (_ : S) (x : Slot X q × Slot Unit H) := ((x.1.1, x.2.2), x.1.2)
  apply array_pullback _ _ g
  intro x
  simp only [placePair, child, g, ← Finset.sum_add_distrib, ← add_mul, h, link]
  simp [ite_and, ite_mul, mul_ite]

theorem child_here (hq : 0 < q) (U : Kernel K q H) :
    array (placePair (child T U a b) a j) ≤ array (placePair T a j) * wire K a b H := by
  let e (s : S) (i : Fin q × Fin H) :=
    (Raw.port {a, a} s i.1, Raw.port {a, b} s i.2)
  have he : signals K e = wire K a b H := by
    rw [show signals K e = _ from signals_mul (Raw.port {a, a}) (Raw.port {a, b}),
      signals_wire, signals_wire, wire_self K a hq, one_mul]
  rw [← he]
  let v (s : S) (y : Slot (Slot X H) q) (i : Fin q × Fin H) :=
    (if s = a then U y.2.1 i.1 y.1.2.1 i.2 else 1) *
    (if s = b then if i.2 = y.1.2.2 then 1 else 0 else 1)
  apply use_signals _ _ e v (fun _ y i => (y.1.1, i.1, y.2.2))
  intro y
  simp only [Fintype.sum_prod_type, v, Finset.prod_mul_distrib]
  simp [e, Raw.port, placePair, child, mul_ite, ite_mul]

theorem child_cross (hq : 0 < q) (L : Fin q → Fin H → Fin P → K)
    (D : Fin q → Fin P → Fin H → K) :
    array (placePair (child T (productKernel L D) a b) c j) ≤
      array (placePair T b j) * (wire K a c H * wire K c b P) := by
  let e' (s : S) (i : Fin P × Fin H) := (Raw.port {c, b} s i.1, Raw.port {a, c} s i.2)
  let e (s : S) (i : Fin q × Fin P × Fin H) := (Raw.port {b, b} s i.1, e' s i.2)
  have he : signals K e = wire K a c H * wire K c b P := by
    rw [show signals K e = _ from signals_mul (Raw.port {b, b}) e',
      show signals K e' = _ from signals_mul (Raw.port {c, b}) (Raw.port {a, c}),
      signals_wire, signals_wire, signals_wire, wire_self K b hq, one_mul, mul_comm]
  rw [← he]
  let v (s : S) (y : Slot (Slot X H) q) (i : Fin q × Fin P × Fin H) :=
    (if s = c then L y.2.1 i.2.2 i.2.1 else 1) *
    (if s = b then D i.1 i.2.1 y.1.2.2 else 1) *
    (if s = a then if i.2.2 = y.1.2.1 then 1 else 0 else 1)
  apply use_signals _ _ e v (fun _ y i => (y.1.1, i.1, y.2.2))
  intro y
  simp only [Fintype.sum_prod_type, v, Finset.prod_mul_distrib]
  simp [e, e', Raw.port, placePair, child, productKernel, Finset.sum_mul, mul_ite, ite_mul]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-! # The wire pseudometric of a spectral point -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S]

def dist (f : Tensor K S →+* ℝ) (a b : S) : ℝ :=
  Real.log (f (wire K a b 2)) / Real.log 2

variable (f : Tensor K S →+* ℝ)

theorem dist_self (a : S) : dist f a a = 0 := by
  simp [dist, wire_self K a (n := 2) (by decide)]

theorem dist_comm (a b : S) : dist f a b = dist f b a := by
  unfold dist
  rw [wire_comm K a b]

variable (hf : Monotone f)
include hf

private theorem price_bounds (a b : S) {n : ℕ} (hn : 0 < n) :
    1 ≤ f (wire K a b n) ∧ f (wire K a b n) ≤ (n : ℝ) := by
  refine ⟨by simpa using hf (one_le_wire K a b hn), ?_⟩
  have h : wire K a b n ≤ (n : Tensor K S) := by
    rw [← shared_all K n]
    exact shared_subset K (Finset.subset_univ _) n
  simpa using hf h

theorem dist_nonneg (a b : S) : 0 ≤ dist f a b :=
  div_nonneg (Real.log_nonneg (price_bounds f hf a b (by decide)).1)
    (Real.log_nonneg (by norm_num))

theorem dist_le_one (a b : S) : dist f a b ≤ 1 := by
  have h := price_bounds f hf a b (n := 2) (by decide)
  exact (div_le_one (Real.log_pos (by norm_num))).mpr
    (Real.log_le_log (zero_lt_one.trans_le h.1) (by simpa using h.2))

theorem price_wire (a b : S) {n : ℕ} (hn : 0 < n) :
    f (wire K a b n) = (n : ℝ) ^ dist f a b := by
  obtain ⟨p, _, _, hp⟩ := TensorSpectrum.exists_power_of_monotone_multiplicative
    (fun k => f (wire K a b k))
    (fun m n _ _ => (congrArg f (shared_mul K {a, b} m n)).trans (f.map_mul _ _))
    (fun _ _ _ h => hf (wire_mono K a b h)) (fun _ h => price_bounds f hf a b h)
  have hp2 := hp 2 (by decide)
  have hd : dist f a b = p := by
    unfold dist
    rw [hp2, Nat.cast_ofNat, Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [hd]
  exact hp n hn

theorem dist_triangle (a b c : S) : dist f a c ≤ dist f a b + dist f b c := by
  have h := hf (wire_triangle K a b c 2)
  rw [f.map_mul] at h
  simp only [price_wire f hf _ _ (n := 2) (by decide), Nat.cast_ofNat,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

section
/-! # Price inequalities for a pair of marked indices -/

namespace OAI.LinearAlgebra.MatrixExponent.Spectral

/-- `V` consists of scaled prices as functions of the two placements.
The split uses an exterior-algebra index at the endpoints `a, b`. -/
structure Splitting {S : Type} (d : S → S → ℝ) (V : (S → S → ℝ) → Prop) : Prop where
  self : ∀ a, d a a = 0
  comm : ∀ a b, d a b = d b a
  triangle : ∀ a b c, d a c ≤ d a b + d b c
  nonneg : ∀ a b, 0 ≤ d a b
  wire : ∀ n : ℕ, 0 < n → V (fun a b => (n : ℝ) ^ d a b)
  swap : ∀ f, V f → V (fun a b => f b a)
  split : ∀ f, V f → ∀ a b, 0 < d a b → ∀ r : ℝ, 0 < r →
    ∃ u v, V u ∧ V v ∧
      (∀ c j, f c j ≤ u c j + v c j) ∧
      (∀ j, u a j ≤ f a j ∧ v b j ≤ f b j) ∧
      (∀ c j, d a c + d c b = d a b →
        u c j ≤ f b j * r ^ d c b ∧ v c j ≤ f a j * r ^ (-d a c))

end OAI.LinearAlgebra.MatrixExponent.Spectral
end

section
/-!
# Convexity of distances between points on metric intervals

In the matrix of four endpoint exponents, keep the diagonal fixed.
On each branch of a split, updating just one off-diagonal entry halves
the difference between the two diagonal sums. All costs of splitting
are additive in base-two logarithmic units.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Splitting

private noncomputable def E (a : ℝ) := (2 : ℝ) ^ a

private theorem shift {x a : ℝ} (hx : x ≤ E a) (b : ℝ) : x * E b ≤ E (a + b) := by
  unfold E at *
  rw [Real.rpow_add (by norm_num)]
  exact mul_le_mul_of_nonneg_right hx (by positivity)

private theorem combine {x y z a : ℝ} (h : x ≤ y + z) (hy : y ≤ E a) (hz : z ≤ E a) :
    x ≤ E (a + 1) := by
  unfold E at *
  rw [Real.rpow_add_one (by norm_num), mul_two]
  exact h.trans (add_le_add hy hz)

variable {S : Type} {d : S → S → ℝ} {V : (S → S → ℝ) → Prop}
variable (H : Splitting d V) {a b c s t x : S} {f : S → S → ℝ} {p : ℝ}

include H

private theorem split_shift (hf : V f) (hab : 0 < d a b) (g : ℝ) :
    ∃ u v, V u ∧ V v ∧
      (∀ c j, f c j ≤ u c j + v c j) ∧
      (∀ j, u a j ≤ f a j ∧ v b j ≤ f b j) ∧
      (∀ c j p, d a c = p * d a b → d c b = (1 - p) * d a b →
        u c j ≤ f b j * E ((1 - p) * g) ∧ v c j ≤ f a j * E (-p * g)) := by
  let r := E (g / d a b)
  obtain ⟨u, v, hu, hv, hsum, hend, hcross⟩ := H.split f hf a b hab r (by unfold r E; positivity)
  have pow_eq (z : ℝ) : r ^ (z * d a b) = E (z * g) := by
    unfold r E
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  refine ⟨u, v, hu, hv, hsum, hend, fun c j p hc hc' => ?_⟩
  have h := hcross c j (by rw [hc, hc']; ring)
  simpa only [hc, hc', ← neg_mul, pow_eq] using h

private theorem interpolate (hf : V f) (hab : 0 < d a b)
    (hc : d a c = p * d a b) (hc' : d c b = (1 - p) * d a b)
    {A B : ℝ} (ha : f a x ≤ E A) (hb : f b x ≤ E B) :
    f c x ≤ E ((1 - p) * A + p * B + 1) := by
  obtain ⟨u, v, _, _, hsum, _, hcross⟩ := H.split_shift hf hab (A - B)
  obtain ⟨hu, hv⟩ := hcross c x p hc hc'
  apply combine (hsum c x)
  · rw [show (1 - p) * A + p * B = B + (1 - p) * (A - B) by ring]
    exact hu.trans (shift hb _)
  · rw [show (1 - p) * A + p * B = A + -p * (A - B) by ring]
    exact hv.trans (shift ha _)

private theorem halve (hab : 0 < d a b) (hst : 0 < d s t)
    (hc : d a c = p * d a b) (hc' : d c b = (1 - p) * d a b)
    (hx : d s x = p * d s t) (hx' : d x t = (1 - p) * d s t)
    (k : ℕ) (hf : V f) {A B C D : ℝ}
    (hA : f a s ≤ E A) (hB : f a t ≤ E B) (hC : f b s ≤ E C) (hD : f b t ≤ E D) :
    f c x ≤ E ((1 - p) * A + p * D + p * (1 - p) * (B + C - A - D) / 2 ^ k + 2 + k) := by
  induction k generalizing f B C with
  | zero =>
    have ha := H.interpolate (H.swap f hf) hst hx hx' hA hB
    have hb := H.interpolate (H.swap f hf) hst hx hx' hC hD
    convert H.interpolate hf hab hc hc' ha hb using 2
    ring
  | succ k ih =>
    let g := (A - C + B - D) / 2
    obtain ⟨u, v, hu, hv, hsum, hend, hcross⟩ := H.split_shift hf hab g
    have left (j : S) : u a j ≤ f b j * E g ∧ v a j ≤ f a j := by
      simpa [E] using hcross a j 0 (by simp [H.self]) (by simp)
    have right (j : S) : u b j ≤ f b j ∧ v b j ≤ f a j * E (-g) := by
      simpa [E] using hcross b j 1 (by simp) (by simp [H.self])
    rw [Nat.cast_succ, ← add_assoc]
    apply combine (hsum c x)
    · have h := ih hu ((hend s).1.trans hA) ((left t).1.trans (shift hD g))
        ((right s).1.trans hC) ((right t).1.trans hD)
      convert h using 2
      unfold g
      rw [pow_succ]
      ring
    · have h := ih hv ((left s).2.trans hA) ((left t).2.trans hB)
        ((right s).2.trans (shift hA (-g))) ((hend t).2.trans hD)
      convert h using 2
      unfold g
      rw [pow_succ]
      ring

private theorem scaled (n : ℕ) : V (fun a b => E (n * d a b)) := by
  simpa only [E, Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_pow, Nat.cast_ofNat]
    using H.wire (2 ^ n) (by positivity)

omit H in
private theorem slope {A B C : ℝ} (h : ∀ n : ℕ, E (n * A) ≤ E (n * B + C)) : A ≤ B := by
  by_contra! hAB
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (A - B))
  have hn' := (div_lt_iff₀ (sub_pos.mpr hAB)).mp hn
  have he := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (h n)
  linarith

private theorem same (h : d a b = 0) (z : S) : d a z = d b z := by
  linarith [H.triangle a b z, H.triangle b a z, H.comm b a]

private theorem one_segment
    (hc : d a c = p * d a b) (hc' : d c b = (1 - p) * d a b) (y : S) :
    d c y ≤ (1 - p) * d a y + p * d b y := by
  rcases (H.nonneg a b).eq_or_lt with hab | hab
  · rw [← hab, mul_zero] at hc hc'
    rw [H.same hc y, ← H.same hc' y]
    exact le_of_eq (by ring)
  apply slope (C := 1)
  intro n
  convert H.interpolate (x := y) (H.scaled n) hab hc hc' le_rfl le_rfl using 2
  ring

/-- Points at the same fraction on two intervals satisfy Busemann convexity.
Neither existence of intermediate points nor separation of sites is required. -/
theorem busemann
    (hc : d a c = p * d a b) (hc' : d c b = (1 - p) * d a b)
    (hx : d s x = p * d s t) (hx' : d x t = (1 - p) * d s t) :
    d c x ≤ (1 - p) * d a s + p * d b t := by
  rcases (H.nonneg a b).eq_or_lt with hab | hab
  · rw [← hab, mul_zero] at hc hc'
    rw [H.same hc s, ← H.same hc' t, H.comm c x, H.comm c s, H.comm c t]
    exact H.one_segment hx hx' c
  rcases (H.nonneg s t).eq_or_lt with hst | hst
  · rw [← hst, mul_zero] at hx hx'
    rw [H.comm a s, H.same hx a, H.comm x a, H.comm b t, ← H.same hx' b, H.comm x b]
    exact H.one_segment hc hc' x
  let A := (1 - p) * d a s + p * d b t
  let R := p * (1 - p) * (d a t + d b s - d a s - d b t)
  have bound (k : ℕ) : d c x ≤ A + R / 2 ^ k := by
    apply slope (C := 2 + k)
    intro n
    convert H.halve hab hst hc hc' hx hx' k (H.scaled n) le_rfl le_rfl le_rfl le_rfl using 2
    unfold A R
    ring
  change d c x ≤ A
  by_contra! h
  obtain ⟨k, hk⟩ := exists_nat_gt (R / (d c x - A))
  have hp : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hz := (div_lt_iff₀ (sub_pos.mpr h)).mp (hk.trans hp)
  have hu := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mp
    (show d c x - A ≤ R / 2 ^ k by linarith [bound k])
  linarith

theorem unique_midpoint
    (hc : d a c = d a b / 2) (hc' : d c b = d a b / 2)
    (hx : d a x = d a b / 2) (hx' : d x b = d a b / 2) :
    d c x = 0 := by
  have h := H.busemann (a := a) (b := b) (c := c) (s := a) (t := b) (x := x)
    (p := 1 / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [H.self, H.self] at h
  linarith [H.nonneg c x]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Splitting
end

/-!
# Busemann comparison for spectral distances

The exterior creation and contraction identity splits the first
marked index. Dividing both children by the price of the catalyst
gives the three inequalities needed for the halving argument.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S X : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S] [Fintype X]
variable (f : Tensor K S →+* ℝ) (hf : Monotone f)

private def family (p : S → S → ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (q : ℕ) (_ : 0 < q) (T : Marked K S X q) (w : ℝ),
    0 ≤ w ∧ p = fun a b => w * f (array (placePair T a b))

include hf

omit [Nonempty S] in
private theorem price_at_most (a b : S) {n : ℕ} {v : ℝ} (hn : (n : ℝ) ≤ v) :
    f (wire K a b n) ≤ v ^ dist f a b := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have h := hf (shared_subset K (Finset.subset_univ {a, b}) 0)
    rw [shared_all, Nat.cast_zero, map_zero] at h
    exact h.trans (Real.rpow_nonneg (by simpa using hn) _)
  · rw [price_wire f hf a b h]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hn (dist_nonneg f hf a b)

private theorem price_cross {q H P : ℕ} (hq : 0 < q) (hH : 0 < H) {r : ℝ} (hr : 0 < r)
    (hP : (P : ℝ) ≤ H * r) (T : Marked K S X q)
    (L : Fin q → Fin H → Fin P → K) (D : Fin q → Fin P → Fin H → K)
    (a b c j : S) (hc : dist f a c + dist f c b = dist f a b) :
    f (array (placePair (child T (productKernel L D) a b) c j)) ≤
      (H : ℝ) ^ dist f a b * (f (array (placePair T b j)) * r ^ dist f c b) := by
  have ht : 0 ≤ f (array (placePair T b j)) := by
    simpa only [map_zero] using hf (zero_le (array (placePair T b j)))
  have h := hf (child_cross T a b c j hq L D)
  rw [f.map_mul, f.map_mul, price_wire f hf a c hH] at h
  refine h.trans ?_
  calc
    _ ≤ f (array (placePair T b j)) * ((H : ℝ) ^ dist f a c * ((H : ℝ) * r) ^ dist f c b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (price_at_most f hf c b hP) (by positivity)) ht
    _ = _ := by
      rw [Real.mul_rpow (Nat.cast_nonneg H) hr.le, ← hc,
        Real.rpow_add (by exact_mod_cast hH : (0 : ℝ) < H)]
      ring

private theorem splits : Splitting (dist f) (family f) where
  self := dist_self f
  comm := dist_comm f
  triangle := dist_triangle f hf
  nonneg := dist_nonneg f hf
  wire n hn := by
    refine ⟨Unit, inferInstance, n, hn, fun _ i k => if i = k then 1 else 0, 1,
      zero_le_one, ?_⟩
    funext a b
    change _ = 1 * f (array (link K a b n))
    rw [one_mul, array_link, price_wire f hf a b hn]
  swap _ h := by
    obtain ⟨X, _, q, hq, T, w, hw, rfl⟩ := h
    refine ⟨X, inferInstance, q, hq, fun y i j => T y j i, w, hw, ?_⟩
    funext a b
    rw [placePair_swap]
  split _ h a b _ r hr := by
    obtain ⟨X, _, q, hq, T, w, hw, rfl⟩ := h
    obtain ⟨H, P, M, hH, hP, hM, L, D, A, B, he⟩ := exterior K q r hr
    let U := productKernel L D
    let V := productKernel (fun i y z => B i z y) (fun k z x => A k x z)
    have huv : ∀ i k x y, U i k x y + V i k y x = if i = k ∧ x = y then 1 else 0 := by
      intro i k x y
      simpa only [U, V, productKernel, mul_comm (B _ _ _)] using he i k x y
    let u := child T U a b
    let v := child T V b a
    let t := (H : ℝ) ^ dist f a b
    have ht : 0 < t := Real.rpow_pos_of_pos (by exact_mod_cast hH) _
    let W := w / t
    have hW : 0 ≤ W := div_nonneg hw ht.le
    have hWt : W * t = w := div_mul_cancel₀ _ ht.ne'
    have scale {x y : ℝ} (h : x ≤ t * y) : W * x ≤ w * y := by
      simpa only [← mul_assoc, hWt] using mul_le_mul_of_nonneg_left h hW
    refine ⟨_, _, ⟨_, inferInstance, q, hq, u, W, hW, rfl⟩,
      ⟨_, inferInstance, q, hq, v, W, hW, rfl⟩, ?_, ?_, ?_⟩
    · intro c j
      have h := hf (child_sum T a b c j U V huv)
      rw [f.map_mul, f.map_add, price_wire f hf a b hH] at h
      dsimp only
      rw [← hWt, ← mul_add, mul_assoc, mul_comm t]
      exact mul_le_mul_of_nonneg_left h hW
    · intro j
      have here (a b : S) (k : Kernel K q H) := hf (child_here T a b j hq k)
      constructor
      · apply scale
        simpa only [f.map_mul, price_wire f hf a b hH, mul_comm, t, u] using here a b U
      · apply scale
        simpa only [f.map_mul, price_wire f hf b a hH, dist_comm f b a, mul_comm, t, v]
          using here b a V
    · intro c j hc
      constructor
      · rw [mul_assoc]
        exact scale (price_cross f hf hq hH hr hP T L D a b c j hc)
      · have hc' : dist f b c + dist f c a = dist f b a := by
          rw [dist_comm f b c, dist_comm f c a, add_comm, hc, dist_comm]
        have hm : (M : ℝ) ≤ (H : ℝ) * r⁻¹ := (le_div_iff₀ hr).mpr hM
        have h := price_cross f hf hq hH (inv_pos.mpr hr) hm T (fun i y z => B i z y)
          (fun k z x => A k x z) b a c j hc'
        rw [dist_comm f b a, dist_comm f c a, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at h
        rw [mul_assoc]
        exact scale h

theorem busemann {a b c s t x : S} {u : ℝ}
    (hc : dist f a c = u * dist f a b) (hc' : dist f c b = (1 - u) * dist f a b)
    (hx : dist f s x = u * dist f s t) (hx' : dist f x t = (1 - u) * dist f s t) :
    dist f c x ≤ (1 - u) * dist f a s + u * dist f b t :=
  (splits f hf).busemann hc hc' hx hx'

theorem unique_midpoint {a b c x : S}
    (hc : dist f a c = dist f a b / 2) (hc' : dist f c b = dist f a b / 2)
    (hx : dist f a x = dist f a b / 2) (hx' : dist f x b = dist f a b / 2) :
    dist f c x = 0 :=
  (splits f hf).unique_midpoint hc hc' hx hx'

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Spectral.Path -/
/-!
# Direct sums as ordinary sums of restrictions

Expanding the source direct sum gives independent local matrices for
each summand. The formula holds in all characteristics.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S I : Type} [Field K] [Fintype S]

abbrev Local (A B : Raw K S) := (s : S) → B.leg s → A.leg s → K

def applyLocal (A : Raw K S) {B : Raw K S} (L : Local A B) (x : ∀ s, B.leg s) : K :=
  ∑ i : A.term, ∏ s, ∑ y : A.leg s, L s (x s) y * A.factor i s y

theorem applyLocal_add (A B C : Raw K S) (L : Local (A + B) C) (x : ∀ s, C.leg s) :
    (A + B).applyLocal L x =
      A.applyLocal (fun s u y => L s u (.inl y)) x +
      B.applyLocal (fun s u y => L s u (.inr y)) x := by
  change (∑ i : A.term ⊕ B.term, ∏ s, ∑ y : A.leg s ⊕ B.leg s,
    L s (x s) y * (A + B).factor i s y) = _
  simp only [Fintype.sum_sum_type]
  change
    (∑ i, ∏ s, ((∑ y, L s (x s) (.inl y) * A.factor i s y) +
      ∑ y : B.leg s, L s (x s) (.inr y) * 0)) +
    (∑ i, ∏ s, ((∑ y : A.leg s, L s (x s) (.inl y) * 0) +
      ∑ y, L s (x s) (.inr y) * B.factor i s y)) = _
  simp only [mul_zero, Finset.sum_const_zero, zero_add, add_zero, applyLocal]

private theorem sum_maps (A : I → Raw K S) (B : Raw K S) (s : Finset I) :
    ∃ C : Raw K S, Tensor.ofRaw C = ∑ i ∈ s, Tensor.ofRaw (A i) ∧
    (∀ L : Local C B, ∃ M : ∀ i, Local (A i) B,
      ∀ x, C.applyLocal L x = ∑ i ∈ s, (A i).applyLocal (M i) x) ∧
    (∀ M : ∀ i, Local (A i) B, ∃ L : Local C B,
      ∀ x, C.applyLocal L x = ∑ i ∈ s, (A i).applyLocal (M i) x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e (L : Local 0 B) (x : ∀ s, B.leg s) : (0 : Raw K S).applyLocal L x = 0 :=
      Finset.sum_eq_zero fun i _ => Empty.elim i
    exact ⟨0, rfl, fun L => ⟨fun _ _ _ _ => 0, e L⟩, fun _ => ⟨fun _ _ _ => 0, e _⟩⟩
  | @insert i s hi ih =>
    obtain ⟨C, he, hl, hr⟩ := ih
    refine ⟨A i + C, by rw [Finset.sum_insert hi, Tensor.ofRaw_add, he], ?_, ?_⟩
    · intro L
      obtain ⟨M, hM⟩ := hl fun s u y => L s u (.inr y)
      refine ⟨Function.update M i (fun s u y => L s u (.inl y)), fun x => ?_⟩
      rw [applyLocal_add, hM, Finset.sum_insert hi, Function.update_self]
      refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    · intro M
      obtain ⟨L, hL⟩ := hr M
      refine ⟨fun s u => Sum.elim (M i s u) (L s u), fun x => ?_⟩
      rw [applyLocal_add, Finset.sum_insert hi]
      exact congrArg _ (hL x)

theorem restriction_sum_iff (A : I → Raw K S) (B : Raw K S) (s : Finset I) :
    Tensor.ofRaw B ≤ ∑ i ∈ s, Tensor.ofRaw (A i) ↔
      ∃ M : ∀ i, Local (A i) B, ∀ x, B.coeff x = ∑ i ∈ s, (A i).applyLocal (M i) x := by
  obtain ⟨C, he, hl, hr⟩ := sum_maps A B s
  rw [← he, Tensor.ofRaw_le]
  constructor
  · rintro ⟨L, hL⟩
    obtain ⟨M, hM⟩ := hl L
    exact ⟨M, fun x => (hL x).trans (hM x)⟩
  · rintro ⟨M, hM⟩
    obtain ⟨L, hL⟩ := hr M
    exact ⟨L, fun x => (hM x).trans (hL x).symm⟩

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

/-! # Bit-label coordinates for arbitrary products of wires -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S E X Y : Type} [Field K] [Fintype S]

private theorem signals_relabel [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : S → X → X) (g : S → Y → Y) (e : X ≃ Y) (h : ∀ v x, e (f v x) = g v (e x)) :
    signals K f = signals K g := by
  apply ofRaw_eq
  refine Raw.relabel e (fun _ => e) (fun i v x => ?_)
  change (if x = f v i then (1 : K) else 0) = if e x = g v (e i) then 1 else 0
  simp only [← h, e.injective.eq_iff]

private def separate (E : Type) : (Option E → Bool) ≃ Fin 2 × (E → Bool) where
  toFun x := (finTwoEquiv.symm (x none), fun e => x (some e))
  invFun x e := e.elim (finTwoEquiv x.1) x.2
  left_inv x := by funext e; cases e <;> simp
  right_inv x := by simp

variable [DecidableEq S]

/-- Keep the bits incident to the given site. -/
def mask (D : E → S × S) (v : S) (x : E → Bool) (e : E) :=
  if (D e).1 = v ∨ (D e).2 = v then x e else false

/-- Each bit is visible at its two endpoints. Other sites see a fixed
dummy value in the same coordinate. -/
theorem signals_prod [Fintype E] [DecidableEq E] (D : E → S × S) :
    signals K (mask D) =
      ∏ e, wire K (D e).1 (D e).2 2 := by
  classical
  refine Fintype.induction_empty_option
    (P := fun T => ∀ [DecidableEq T] (D : T → S × S),
      signals K (mask D) = ∏ e, wire K (D e).1 (D e).2 2)
    ?_ ?_ ?_ E D
  · intro A B _ e ih _ F
    let := Fintype.ofEquiv B e.symm
    rw [← e.prod_comp (fun j => wire K (F j).1 (F j).2 2)]
    refine (signals_relabel _ _ (e.symm.arrowCongr (Equiv.refl Bool)) ?_).trans
      (ih (fun i => F (e i)))
    intro v x
    rfl
  · intro _ F
    rw [Finset.prod_of_isEmpty]
    apply ofRaw_eq
    let e := Equiv.ofUnique (PEmpty → Bool) Unit
    refine Raw.relabel e (fun _ => e) (fun i v x => ?_)
    change (if x = mask F v i then (1 : K) else 0) = 1
    rw [if_pos (Subsingleton.elim _ _)]
  · intro A _ ih _ F
    rw [Fintype.prod_option, ← ih (fun i => F (some i)),
      ← signals_wire, ← signals_mul]
    apply signals_relabel _ _ (separate A)
    intro v x
    apply Prod.ext
    · change finTwoEquiv.symm (mask F v x none) = Raw.port _ v (finTwoEquiv.symm (x none))
      simp only [mask, Raw.port, Finset.mem_insert, Finset.mem_singleton,
        eq_comm (a := v)]
      split <;> rfl
    · rfl

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-! # From a direct-sum restriction to local bit tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

open Classical

variable {K S E I : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype E]

private def expose (D : E → S × S) (v : S) (x y : E → Bool) (e : E) : Bool :=
  if (D e).1 = v then x e else if (D e).2 = v then y e else false

private def graph (K : Type) [Field K] (D : E → S × S) : Raw K S :=
  ⟨fun _ => E → Bool, E → Bool, fun i s x => if x = mask D s i then 1 else 0⟩

private theorem graph_coeff (D : E → S × S) (hd : ∀ e, (D e).1 ≠ (D e).2)
    (x y : E → Bool) :
    (graph K D).coeff (fun v => expose D v x y) = if x = y then 1 else 0 := by
  change (∑ i : E → Bool, ∏ v, if expose D v x y = mask D v i then (1 : K) else 0) = _
  rw [Fintype.sum_eq_single x]
  · by_cases h : x = y
    · subst y
      rw [if_pos rfl]
      apply Finset.prod_eq_one
      intro v _
      apply if_pos
      funext e
      by_cases ha : (D e).1 = v <;> simp [mask, expose, ha]
    · rw [if_neg h]
      obtain ⟨e, he⟩ := Function.ne_iff.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ (D e).2)
      apply if_neg
      intro eq
      exact he (by simpa [expose, mask, hd e] using (congrFun eq e).symm)
  · intro i hi
    obtain ⟨e, he⟩ := Function.ne_iff.mp hi
    apply Finset.prod_eq_zero (Finset.mem_univ (D e).1)
    apply if_neg
    intro eq
    exact he (by simpa [expose, mask] using (congrFun eq e).symm)

variable {J : I → Type} [Fintype I] [∀ i, Fintype (J i)]

private theorem packet_of_graph (D : E → S × S) (hd : ∀ e, (D e).1 ≠ (D e).2)
    (W : (i : I) → J i → S × S)
    (h : ofRaw (graph K D) ≤ ∑ i, ofRaw (graph K (W i))) :
    Packet K D W := by
  obtain ⟨L, hL⟩ := (Raw.restriction_sum_iff (fun i => graph K (W i)) (graph K D) Finset.univ).mp h
  change (i : I) → S → (E → Bool) → (J i → Bool) → K at L
  refine ⟨fun i v x y u => L i v (expose D v x y) (mask (W i) v u), ?_, ?_⟩
  · intro i v x y u x' y' u' hx hy hu
    apply congrArg₂ (L i v)
    · funext e
      unfold expose
      split
      · exact hx _ ‹_›
      split
      · exact hy _ ‹_›
      · rfl
    · funext e
      unfold mask
      split
      · exact hu _ ‹_›
      · rfl
  · intro x y
    refine (graph_coeff D hd x y).symm.trans ((hL _).trans ?_)
    change (∑ i, ∑ u : J i → Bool, ∏ v, ∑ z, L i v (expose D v x y) z *
      if z = mask (W i) v u then 1 else 0) = _
    simp [mul_ite]

/-- Expanding the direct sum and acting on the shared-label
coordinates gives one independent sum of local products per summand. -/
theorem packet_of_restriction (D : E → S × S) (hd : ∀ e, (D e).1 ≠ (D e).2)
    (W : (i : I) → J i → S × S)
    (h : (∏ e, wire K (D e).1 (D e).2 2) ≤ ∑ i, ∏ e, wire K (W i e).1 (W i e).2 2) :
    Packet K D W := by
  apply packet_of_graph D hd W
  have eq {A : Type} [Fintype A] (P : A → S × S) :
      ofRaw (graph K P) = ∏ e, wire K (P e).1 (P e).2 2 := signals_prod P
  simpa only [eq] using h

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-! # Serial composition of exact wire packets -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet

open Classical Finset

variable {K S E X Y : Type} [Field K] [Fintype S] [Fintype E] [Fintype X] [Fintype Y]

private def fill (b : E → S) (v : S) (x : {e // b e = v} → Bool) (e : E) :=
  if h : b e = v then x ⟨e, h⟩ else false

private theorem contract (b : E → S) (f : S → (E → Bool) → K)
    (loc : ∀ v x y, (∀ e, b e = v → x e = y e) → f v x = f v y) :
    (∏ v, ∑ z, f v (fill b v z)) = ∑ z, ∏ v, f v z := by
  let e : (E → Bool) ≃ (∀ v, {j // b j = v} → Bool) :=
    ((Equiv.sigmaFiberEquiv b).symm.arrowCongr (Equiv.refl _)).trans
      (Equiv.piCurry fun v (_ : {j // b j = v}) => Bool)
  rw [Fintype.prod_sum, ← e.sum_comp]
  apply sum_congr rfl
  intro z _
  exact prod_congr rfl fun v _ => loc _ _ _ (fun i hi => by rw [fill, dif_pos hi]; rfl)

/-- Joining the last endpoint of each first demand to the first endpoint
of its successor requires no additional wires, even when sites coincide. -/
def Rule.series {a b c : E → S} {W : X → S × S} {U : Y → S × S}
    (hf : Rule K (fun e => (a e, b e)) (fun _ : Unit => W))
    (hg : Rule K (fun e => (b e, c e)) (fun _ : Unit => U)) :
    Rule K (fun e => (a e, c e)) (fun _ : Unit => Sum.elim W U) := by
  obtain ⟨f, lf, sf⟩ := hf
  obtain ⟨g, lg, sg⟩ := hg
  let L (x y : E → Bool) (u : X ⊕ Y → Bool) (v : S) (z : E → Bool) :=
    f () v x z (u ∘ Sum.inl) * g () v z y (u ∘ Sum.inr)
  have loc x y u v z z' (hz : ∀ e, b e = v → z e = z' e) : L x y u v z = L x y u v z' :=
    congrArg₂ (· * ·)
      (lf _ _ _ _ _ _ _ _ (fun _ _ => rfl) hz (fun _ _ => rfl))
      (lg _ _ _ _ _ _ _ _ hz (fun _ _ => rfl) (fun _ _ => rfl))
  refine ⟨fun _ v x y u => ∑ z, L x y u v (fill b v z), ?_, ?_⟩
  · intro _ v x y u x' y' u' hx hy hu
    refine sum_congr rfl fun z _ => congrArg₂ (· * ·) ?_ ?_
    · exact lf _ _ _ _ _ _ _ _ hx (fun _ _ => rfl) (fun e h => hu (.inl e) h)
    · exact lg _ _ _ _ _ _ _ _ (fun _ _ => rfl) hy (fun e h => hu (.inr e) h)
  · intro x y
    simp only [Fintype.sum_unique] at sf sg ⊢
    simp_rw [contract b _ (loc x y _)]
    rw [sum_comm]
    have expand (z : E → Bool) :
        (∑ u, ∏ v, L x y u v z) =
          (if x = z then (1 : K) else 0) * (if z = y then 1 else 0) := by
      rw [sf x z, sg z y, sum_mul_sum,
        ← (Equiv.sumArrowEquivProdArrow X Y Bool).symm.sum_comp, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro w _
      rw [← prod_mul_distrib]
      rfl
    calc
      _ = ∑ z, (if x = z then (1 : K) else 0) * (if z = y then 1 else 0) := by simp
      _ = _ := by
        apply sum_congr rfl
        intro z _
        exact (expand z).symm.trans (sum_congr (by ext; simp) (fun _ _ => rfl))

/-- Several paths may share sites. Their wire variables remain distinct. -/
def Rule.path (K : Type) [Field K] (D : ℕ → E → S) (n : ℕ) :
    Rule K (fun e => (D 0 e, D n e))
      (fun _ : Unit => fun q : Fin n × E => (D q.1.val q.2, D (q.1.val + 1) q.2)) := by
  let left (x : E → Bool) (u : Fin n × E → Bool) : Fin (n + 1) → E → Bool :=
    Fin.cons x (Function.curry u)
  let right (y : E → Bool) (u : Fin n × E → Bool) : Fin (n + 1) → E → Bool :=
    Fin.snoc (Function.curry u) y
  let ok v x y u := ∀ (i : Fin (n + 1)) e, D i.val e = v → left x u i e = right y u i e
  refine ⟨fun _ v x y u => if ok v x y u then 1 else 0, ?_, ?_⟩
  · intro _ v x y u x' y' u' hx hy hu
    have hl (i : Fin (n + 1)) e (he : D i.val e = v) : left x u i e = left x' u' i e := by
      induction i using Fin.cases with
      | zero => exact hx e he
      | succ i => simpa [left] using hu (i, e) (.inr he)
    have hr (i : Fin (n + 1)) e (he : D i.val e = v) : right y u i e = right y' u' i e := by
      induction i using Fin.lastCases with
      | last => simpa [right] using hy e he
      | cast i => simpa [right] using hu (i, e) (.inl he)
    have he : ok v x y u ↔ ok v x' y' u' :=
      ⟨fun h i e hi => (hl i e hi).symm.trans ((h i e hi).trans (hr i e hi)),
       fun h i e hi => (hl i e hi).trans ((h i e hi).trans (hr i e hi).symm)⟩
    simp only [he]
  · intro x y
    let z (p : Fin n × E) := x p.2
    have unique (u : Fin n × E → Bool) (hu : ∀ v, ok v x y u) : x = y ∧ u = z := by
      have eq (i : Fin (n + 1)) e : left x u i e = right y u i e := hu _ i e rfl
      have same (i : Fin (n + 1)) e : left x u i e = x e := by
        induction i using Fin.induction with
        | zero => rfl
        | succ i ih => simpa [left, right] using (eq i.castSucc e).symm.trans ih
      constructor
      · funext e
        simpa [right] using ((same (Fin.last n) e).symm.trans (eq (Fin.last n) e))
      · funext ⟨i, e⟩
        simpa [left, z] using same i.succ e
    have zero (u : Fin n × E → Bool) (hu : ¬(x = y ∧ u = z)) :
        (∏ v, if ok v x y u then (1 : K) else 0) = 0 := by
      obtain ⟨v, hv⟩ := not_forall.mp (fun h => hu (unique u h))
      exact prod_eq_zero (mem_univ v) (if_neg hv)
    simp only [Fintype.sum_unique]
    rw [sum_eq_single z]
    rotate_left
    · exact fun u _ hu => zero u (fun h => hu h.2)
    · simp
    by_cases he : x = y
    · subst y
      have hl (i : Fin (n + 1)) e : left x z i e = x e := by
        induction i using Fin.cases <;> simp [left, z]
      have hr (i : Fin (n + 1)) e : right x z i e = x e := by
        induction i using Fin.lastCases <;> simp [right, z]
      simp [ok, hl, hr]
    · rw [if_neg he, zero z (fun h => he h.1)]

theorem series {a b c : E → S} {W : X → S × S} {U : Y → S × S}
    (hf : Packet K (fun e => (a e, b e)) (fun _ : Unit => W))
    (hg : Packet K (fun e => (b e, c e)) (fun _ : Unit => U)) :
    Packet K (fun e => (a e, c e)) (fun _ : Unit => Sum.elim W U) :=
  (Rule.series hf.rule hg.rule).packet

theorem path (K : Type) [Field K] (D : ℕ → E → S) (n : ℕ) :
    Packet K (fun e => (D 0 e, D n e))
      (fun _ : Unit => fun q : Fin n × E => (D q.1.val q.2, D (q.1.val + 1) q.2)) :=
  (Rule.path K D n).packet

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
end

/-! # Reindexing a packet and keeping extra wires unchanged -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet

open Classical

variable {K S U E Z I : Type} {J : I → Type} [Field K]

/-- Disjoint union of two indexed families of directed edges. -/
def together (D : E → S × S) (L : Z → U × U) : E ⊕ Z → (S ⊕ U) × (S ⊕ U)
  | .inl e => (.inl (D e).1, .inl (D e).2)
  | .inr e => (.inr (L e).1, .inr (L e).2)

variable [Fintype Z]

def checkAt (K : Type) [Field K] (l : Z → U) (v : U) (x u : Z → Bool) : K :=
  if ∀ e, l e = v → x e = u e then 1 else 0

private theorem check_congr {l : Z → U} {v : U} {x y u w : Z → Bool}
    (hx : ∀ e, l e = v → x e = y e) (hu : ∀ e, l e = v → u e = w e) :
    checkAt K l v x u = checkAt K l v y w := by
  have he : (∀ e, l e = v → x e = u e) ↔ (∀ e, l e = v → y e = w e) := by
    constructor <;> intro h e hv
    · rw [← hx e hv, ← hu e hv, h e hv]
    · rw [hx e hv, hu e hv, h e hv]
  simp only [checkAt, he]

variable [Fintype U]

private theorem check_prod (l : Z → U) (x u : Z → Bool) :
    (∏ v, checkAt K l v x u) = if x = u then 1 else 0 := by
  by_cases h : x = u
  · simp [checkAt, h]
  obtain ⟨e, he⟩ := Function.ne_iff.mp h
  rw [if_neg h]
  exact Finset.prod_eq_zero (Finset.mem_univ (l e)) (if_neg (fun h => he (h e rfl)))

variable [Fintype S] [Fintype E] [Fintype I] [∀ i, Fintype (J i)]
  {D : E → S × S} {W : (i : I) → J i → S × S}

def Rule.reindex (h : Rule K D W) (e : Z ≃ E) : Rule K (D ∘ e) W := by
  let f := h.entry
  have hl := h.local'
  have hi := h.eval
  refine ⟨fun i v x y u => f i v (x ∘ e.symm) (y ∘ e.symm) u, ?_, ?_⟩
  · intro i v x y u x' y' u' hx hy hu
    exact hl i v _ _ _ _ _ _ (fun j hj => hx _ (by simpa using hj))
      (fun j hj => hy _ (by simpa using hj)) hu
  · intro x y
    have he : x ∘ e.symm = y ∘ e.symm ↔ x = y :=
      (e.arrowCongr (Equiv.refl Bool)).injective.eq_iff
    simpa only [he] using hi (x ∘ e.symm) (y ∘ e.symm)

theorem reindex (h : Packet K D W) (e : Z ≃ E) : Packet K (D ∘ e) W :=
  (h.rule.reindex e).packet

/-- Keeping a wire costs one additional supply bit and no selector. -/
def Rule.keep (h : Rule K D W) (L : Z → U × U) :
    Rule K (together D L) (fun i => together (W i) L) := by
  let f := h.entry
  have hl := h.local'
  have hi := h.eval
  let g (i : I) (v : S ⊕ U) (x y : E ⊕ Z → Bool) (u : J i ⊕ Z → Bool) :=
    Sum.elim (fun s => f i s (x ∘ Sum.inl) (y ∘ Sum.inl) (u ∘ Sum.inl))
      (fun s => checkAt K (fun e => (L e).1) s (x ∘ Sum.inr) (u ∘ Sum.inr) *
        checkAt K (fun e => (L e).2) s (y ∘ Sum.inr) (u ∘ Sum.inr)) v
  refine ⟨g, ?_, ?_⟩
  · intro i v x y u x' y' u' hx hy hu
    cases v with
    | inl s =>
      exact hl i s _ _ _ _ _ _ (fun e he => hx (.inl e) (congrArg Sum.inl he))
        (fun e he => hy (.inl e) (congrArg Sum.inl he))
        (fun e he => hu (.inl e) (he.imp (congrArg Sum.inl) (congrArg Sum.inl)))
    | inr s =>
      apply congrArg₂ (· * ·)
      · exact check_congr (fun e he => hx (.inr e) (congrArg Sum.inr he))
          (fun e he => hu (.inr e) (.inl (congrArg Sum.inr he)))
      · exact check_congr (fun e he => hy (.inr e) (congrArg Sum.inr he))
          (fun e he => hu (.inr e) (.inr (congrArg Sum.inr he)))
  · intro x y
    have he : x = y ↔ x ∘ Sum.inl = y ∘ Sum.inl ∧ x ∘ Sum.inr = y ∘ Sum.inr :=
      (Equiv.sumArrowEquivProdArrow E Z Bool).injective.eq_iff.symm.trans Prod.ext_iff
    have delta : (if x = y then (1 : K) else 0) =
        (if x ∘ Sum.inl = y ∘ Sum.inl then 1 else 0) *
        (if x ∘ Sum.inr = y ∘ Sum.inr then 1 else 0) := by
      simp only [he, ite_and, ite_mul, one_mul, zero_mul]
    rw [delta, hi, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    let : DecidableEq (J i ⊕ Z) := Classical.decEq _
    rw [← (Equiv.sumArrowEquivProdArrow (J i) Z Bool).symm.sum_comp, Fintype.sum_prod_type,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    simp only [Fintype.prod_sum_type, g, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib,
      check_prod]
    change _ = ∑ w : Z → Bool, (∏ s, f i s (x ∘ Sum.inl) (y ∘ Sum.inl) u) *
      ((if x ∘ Sum.inr = w then 1 else 0) * (if y ∘ Sum.inr = w then 1 else 0))
    simp only [f, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem keep (h : Packet K D W) (L : Z → U × U) :
    Packet K (together D L) (fun i => together (W i) L) :=
  (h.rule.keep L).packet

def Rule.supplies_equiv {C : I → Type} [∀ i, Fintype (C i)]
    (h : Rule K D W) (e : ∀ i, C i ≃ J i) :
    Rule K D (fun i => W i ∘ e i) := by
  let f := h.entry
  have loc := h.local'
  have eval := h.eval
  refine ⟨fun i v x y z => f i v x y (z ∘ (e i).symm), ?_, ?_⟩
  · intro i v x y z x' y' z' hx hy hz
    exact loc i v _ _ _ _ _ _ hx hy (fun b hb => hz ((e i).symm b) (by simpa using hb))
  · intro x y
    rw [eval]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ((e i).arrowCongr (Equiv.refl Bool)).sum_comp]
    rfl

theorem supplies_equiv {C : I → Type} [∀ i, Fintype (C i)]
    (h : Packet K D W) (e : ∀ i, C i ≃ J i) :
    Packet K D (fun i => W i ∘ e i) :=
  (h.rule.supplies_equiv e).packet

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
end

/-! # Parallel composition and placement of wire packets -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet

open Classical

variable {K : Type} [Field K]

/-- Identify sites along an arbitrary map, multiplying the tables in each fiber. -/
def Rule.place {S U E I : Type} {J : I → Type}
    [Fintype S] [Fintype U] [Fintype E] [Fintype I] [∀ i, Fintype (J i)]
    {D : E → S × S} {W : (i : I) → J i → S × S}
    (h : Rule K D W) (g : S → U) :
    Rule K (fun e => (g (D e).1, g (D e).2)) (fun i e => (g (W i e).1, g (W i e).2)) := by
  obtain ⟨f, hloc, hid⟩ := h
  refine ⟨fun i v x y u => ∏ w ∈ Finset.univ.filter (fun w => g w = v), f i w x y u, ?_, ?_⟩
  · intro i v x y u x' y' u' hx hy hu
    apply Finset.prod_congr rfl
    intro w hw
    have he := (Finset.mem_filter.mp hw).2
    exact hloc i w _ _ _ _ _ _
      (fun e h => hx e ((congrArg g h).trans he))
      (fun e h => hy e ((congrArg g h).trans he))
      (fun e h => hu e (h.imp (fun h => (congrArg g h).trans he) (fun h => (congrArg g h).trans he)))
  · intro x y
    rw [hid x y]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro u _
    exact (Finset.prod_fiberwise Finset.univ g (fun v => f i v x y u)).symm

theorem place {S U E I : Type} {J : I → Type}
    [Fintype S] [Fintype U] [Fintype E] [Fintype I] [∀ i, Fintype (J i)]
    {D : E → S × S} {W : (i : I) → J i → S × S}
    (h : Packet K D W) (g : S → U) :
    Packet K (fun e => (g (D e).1, g (D e).2)) (fun i e => (g (W i e).1, g (W i e).2)) :=
  (h.rule.place g).packet

variable {A : Type} {S E I : A → Type} {J : (a : A) → I a → Type}

/-- Demand legs keep their component labels. -/
def parallelDemand (D : (a : A) → E a → S a × S a) (e : Sigma E) : Sigma S × Sigma S :=
  (⟨e.1, (D e.1 e.2).1⟩, ⟨e.1, (D e.1 e.2).2⟩)

/-- Each component activates its own supply according to its own selector. -/
def parallelSupply (W : (a : A) → (i : I a) → J a i → S a × S a)
    (i : ∀ a, I a) (e : Sigma (fun a => J a (i a))) : Sigma S × Sigma S :=
  parallelDemand (fun a => W a (i a)) e

private def parts (E : A → Type) : (Sigma E → Bool) ≃ ((a : A) → E a → Bool) where
  toFun x a e := x ⟨a, e⟩
  invFun x e := x e.1 e.2
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype A] [DecidableEq A] [∀ a, Fintype (S a)] [∀ a, Fintype (E a)]
  [∀ a, Fintype (I a)] [∀ a i, Fintype (J a i)]

/-- The selector set is a Cartesian product. Assignments to different
components remain independent even when their endpoints coincide. -/
def Rule.parallel {D : (a : A) → E a → S a × S a}
    {W : (a : A) → (i : I a) → J a i → S a × S a}
    (h : ∀ a, Rule K (D a) (W a)) : Rule K (parallelDemand D) (parallelSupply W) := by
  let f a := (h a).entry
  have hloc a := (h a).local'
  have hid a := (h a).eval
  refine ⟨fun i v x y u =>
    f v.1 (i v.1) v.2 (parts E x v.1) (parts E y v.1) (parts _ u v.1), ?_, ?_⟩
  · rintro i ⟨a, v⟩ x y u x' y' u' hx hy hu
    apply hloc
    · intro e he
      exact hx ⟨a, e⟩ (congrArg (Sigma.mk a) he)
    · intro e he
      exact hy ⟨a, e⟩ (congrArg (Sigma.mk a) he)
    · intro e he
      exact hu ⟨a, e⟩ (he.imp (congrArg (Sigma.mk a)) (congrArg (Sigma.mk a)))
  · intro x y
    have delta : (if x = y then (1 : K) else 0) =
        ∏ a, if parts E x a = parts E y a then 1 else 0 := by
      by_cases he : x = y
      · simp [he]
      · rw [if_neg he]
        obtain ⟨a, ha⟩ := Function.ne_iff.mp ((parts E).injective.ne he)
        exact (Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)).symm
    rw [delta]
    simp_rw [hid]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.prod_sum, ← (parts (fun a => J a (i a))).sum_comp]
    refine Finset.sum_congr (by ext; simp) ?_
    intro u _
    rw [Fintype.prod_sigma]

theorem parallel {D : (a : A) → E a → S a × S a}
    {W : (a : A) → (i : I a) → J a i → S a × S a}
    (h : ∀ a, Packet K (D a) (W a)) : Packet K (parallelDemand D) (parallelSupply W) :=
  (Rule.parallel (fun a => (h a).rule)).packet

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
end

/-! # Selecting and deploying exact wire packets -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
open scoped Classical

variable {F S A B I : Type} [Field F] [Fintype S] [Fintype A] [Fintype B] [Fintype I]
  {J : I → Type} [∀ i, Fintype (J i)] {D : A → S × S} {W : (i : I) → J i → S × S}

/-- Pin both ends of each unused demand to zero. -/
def Rule.select (h : Rule F D W) (e : B ↪ A) : Rule F (fun a => D (e a)) W := by
  let fill (x : B → Bool) (a : A) := if ha : ∃ b, e b = a then x ha.choose else false
  have read (x : B → Bool) (b : B) : fill x (e b) = x b := by
    have hh : ∃ c, e c = e b := ⟨b, rfl⟩
    simp only [fill, dif_pos hh, e.injective hh.choose_spec]
  have inj : Function.Injective fill := by
    intro x y eq
    funext b
    simpa only [read] using congrFun eq (e b)
  have same (x y : B → Bool) (a : A) (hx : ∀ b, e b = a → x b = y b) :
      fill x a = fill y a := by
    unfold fill
    split
    · rename_i ha
      exact hx _ ha.choose_spec
    · rfl
  obtain ⟨f, loc, eval⟩ := h
  refine ⟨fun i v x y => f i v (fill x) (fill y), ?_, ?_⟩
  · intro i v x y u x' y' u' hx hy hu
    exact loc i v _ _ _ _ _ _
      (fun a ha => same _ _ _ (fun b hb => hx b (by simp only [hb, ha])))
      (fun a ha => same _ _ _ (fun b hb => hy b (by simp only [hb, ha]))) hu
  · intro x y
    simpa only [inj.eq_iff] using eval (fill x) (fill y)

/-- Parallel one-term packets need no selector. -/
def Rule.parallel_one {S E J : A → Type} [∀ a, Fintype (S a)]
    [∀ a, Fintype (E a)] [∀ a, Fintype (J a)]
    {D : (a : A) → E a → S a × S a} {W : (a : A) → J a → S a × S a}
    (h : ∀ a, Rule F (D a) (fun _ : Unit => W a)) :
    Rule F (parallelDemand D) (fun _ : Unit => parallelDemand W) := by
  obtain ⟨f, loc, eval⟩ := Rule.parallel h
  refine ⟨fun _ => f default, fun _ => loc default, fun x y => ?_⟩
  simpa only [Fintype.sum_unique] using eval x y

/-- Exchange the two endpoints of every demand. -/
def Rule.reverse (h : Rule F D W) : Rule F (fun a => ((D a).2, (D a).1)) W := by
  obtain ⟨f, loc, eval⟩ := h
  exact ⟨fun i v x y => f i v y x,
    fun i v _ _ _ _ _ _ hx hy hu => loc i v _ _ _ _ _ _ hy hx hu,
    fun x y => by simpa only [eq_comm (a := y)] using eval y x⟩

/-- Join the two output legs of a pair of demands by one new supply
wire. The input legs become the endpoints of a single demand. -/
def Rule.join_outputs {a b : A × Bool → S} {W : B → S × S}
    (h : Rule F (fun e => (a e, b e)) (fun _ : Unit => W)) :
    Rule F (fun e => (a (e, false), a (e, true)))
      (fun _ : Unit => Sum.elim W (fun e => (b (e, false), b (e, true)))) := by
  obtain ⟨f, loc, eval⟩ := h
  let pair (x y : A → Bool) (q : A × Bool) := if q.2 then y q.1 else x q.1
  have eq (x y z : A → Bool) : pair x y = z ∘ Prod.fst ↔ x = z ∧ y = z := by
    refine ⟨fun he => ⟨funext fun e => congrFun he (e, false), funext fun e => congrFun he (e, true)⟩, ?_⟩
    rintro ⟨rfl, rfl⟩
    funext ⟨e, t⟩
    cases t <;> rfl
  refine ⟨fun _ v x y z => f () v (pair x y) (fun e => z (.inr e.1)) (z ∘ Sum.inl), ?_, ?_⟩
  · intro _ v x y z x' y' z' hx hy hz
    apply loc
    · rintro ⟨e, _|_⟩ he
      · exact hx _ he
      · exact hy _ he
    · rintro ⟨e, _|_⟩ he
      · exact hz (.inr e) (.inl he)
      · exact hz (.inr e) (.inr he)
    · exact fun e he => hz (.inl e) he
  · intro x y
    simp only [Fintype.sum_unique]
    trans ∑ z : B ⊕ A → Bool, ∏ v, f () v (pair x y) (fun e => z (.inr e.1)) (z ∘ Sum.inl)
    swap
    · exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
    rw [← (Equiv.sumArrowEquivProdArrow B A Bool).symm.sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    change _ = ∑ z : A → Bool, ∑ u : B → Bool, ∏ v, f () v (pair x y) (z ∘ Prod.fst) u
    simp only [Fintype.sum_unique] at eval
    simp_rw [← eval, eq, ite_and]
    simp [eq_comm]

/-- Reindex the supply of a one-term packet. -/
def Rule.supply_equiv {C : Type} [Fintype C] {W : B → S × S}
    (h : Rule F D (fun _ : Unit => W)) (e : C ≃ B) :
    Rule F D (fun _ : Unit => W ∘ e) :=
  h.supplies_equiv (fun _ => e)

/-- Replace each single-bit wire by a bundle of independent bits. -/
def Rule.bundle {W : B → S × S} (h : Rule F D (fun _ : Unit => W)) (b : ℕ) :
    Rule F (fun a : A × Fin b => D a.1) (fun _ : Unit => fun z : B × Fin b => W z.1) := by
  let read (C : Type) (x : C × Fin b → Bool) (i : Fin b) (j : C) := x (j, i)
  refine ⟨fun _ v x y u => ∏ i : Fin b, h.entry () v (read _ x i) (read _ y i) (read _ u i),
    ?_, ?_⟩
  · intro _ v x y u x' y' u' hx hy hu
    apply Finset.prod_congr rfl
    exact fun i _ => h.local' _ _ _ _ _ _ _ _
      (fun t ht => hx (t, i) ht) (fun t ht => hy (t, i) ht) (fun t ht => hu (t, i) ht)
  · intro x y
    let e : (B × Fin b → Bool) ≃ (Fin b → B → Bool) :=
      ((Equiv.prodComm _ _).arrowCongr (.refl _)).trans (Equiv.curry _ _ _)
    have delta : (if x = y then (1 : F) else 0) =
        ∏ i, if read _ x i = read _ y i then (1 : F) else 0 := by
      by_cases he : x = y
      · simp [he]
      · rw [if_neg he]
        obtain ⟨⟨t, i⟩, hi⟩ := Function.ne_iff.mp he
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (fun he => hi (congrFun he t)))
    simp only [Fintype.sum_unique]
    rw [delta]
    simp_rw [h.eval, Fintype.sum_unique]
    rw [Fintype.prod_sum, ← e.sum_comp]
    refine Finset.sum_congr (by ext; simp) (fun z _ => ?_)
    rw [Finset.prod_comm]
    rfl

theorem select (h : Packet F D W) (e : B ↪ A) : Packet F (fun a => D (e a)) W :=
  (Rule.select h.rule e).packet

theorem parallel_one {S E J : A → Type} [∀ a, Fintype (S a)]
    [∀ a, Fintype (E a)] [∀ a, Fintype (J a)]
    {D : (a : A) → E a → S a × S a} {W : (a : A) → J a → S a × S a}
    (h : ∀ a, Packet F (D a) (fun _ : Unit => W a)) :
    Packet F (parallelDemand D) (fun _ : Unit => parallelDemand W) :=
  (Rule.parallel_one (fun i => (h i).rule)).packet

theorem reverse (h : Packet F D W) : Packet F (fun a => ((D a).2, (D a).1)) W :=
  (Rule.reverse h.rule).packet

theorem join_outputs {a b : A × Bool → S} {W : B → S × S}
    (h : Packet F (fun e => (a e, b e)) (fun _ : Unit => W)) :
    Packet F (fun e => (a (e, false), a (e, true)))
      (fun _ : Unit => Sum.elim W (fun e => (b (e, false), b (e, true)))) :=
  (Rule.join_outputs h.rule).packet

theorem supply_equiv {C : Type} [Fintype C] {W : B → S × S}
    (h : Packet F D (fun _ : Unit => W)) (e : C ≃ B) :
    Packet F D (fun _ : Unit => W ∘ e) :=
  (Rule.supply_equiv h.rule e).packet

theorem bundle {W : B → S × S} (h : Packet F D (fun _ : Unit => W)) (b : ℕ) :
    Packet F (fun a : A × Fin b => D a.1) (fun _ : Unit => fun z : B × Fin b => W z.1) :=
  (Rule.bundle h.rule b).packet

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
end

/-! # A wire packet from a partition of its demands -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
open Classical Finset

variable {K S E X Y : Type} [Field K] [Fintype S] [Fintype E] [Fintype X] [Fintype Y]

/-- Independent supply bits serve the selected demands and their complement. -/
def Rule.partition (G : E → Prop) [DecidablePred G]
    (D : E → S × S) {W : X → S × S} {U : Y → S × S}
    (hf : Rule K (fun e : {i // G i} => D e.1) (fun _ : Unit => W))
    (hg : Rule K (fun e : {i // ¬ G i} => D e.1) (fun _ : Unit => U)) :
    Rule K D (fun _ : Unit => Sum.elim W U) := by
  obtain ⟨f, lf, sf⟩ := hf
  obtain ⟨g, lg, sg⟩ := hg
  let lo (x : E → Bool) (i : {i // G i}) := x i
  let hi (x : E → Bool) (i : {i // ¬G i}) := x i
  refine ⟨fun _ v x y u => f () v (lo x) (lo y) (u ∘ Sum.inl) *
    g () v (hi x) (hi y) (u ∘ Sum.inr), ?_, ?_⟩
  · intro _ v x y u x' y' u' hx hy hu
    refine congrArg₂ (· * ·) ?_ ?_
    · exact lf _ _ _ _ _ _ _ _ (fun e h => hx e.1 h) (fun e h => hy e.1 h) (fun e h => hu (.inl e) h)
    · exact lg _ _ _ _ _ _ _ _ (fun e h => hx e.1 h) (fun e h => hy e.1 h) (fun e h => hu (.inr e) h)
  · intro x y
    have eq : x = y ↔ lo x = lo y ∧ hi x = hi y := by
      refine ⟨fun h => ⟨congrArg lo h, congrArg hi h⟩, ?_⟩
      rintro ⟨hl, hr⟩
      funext e
      by_cases he : G e
      · exact congrFun hl ⟨e, he⟩
      · exact congrFun hr ⟨e, he⟩
    have delta : (if x = y then (1 : K) else 0) =
        (if lo x = lo y then (1 : K) else 0) * (if hi x = hi y then (1 : K) else 0) := by
      simp only [eq, ite_and, ite_mul, one_mul, zero_mul]
    simp only [Fintype.sum_unique] at sf sg ⊢
    rw [delta, sf, sg, sum_mul_sum]
    let H (z : X ⊕ Y → Bool) := ∏ v, f () v (lo x) (lo y) (z ∘ Sum.inl) *
      g () v (hi x) (hi y) (z ∘ Sum.inr)
    trans ∑ z, H z
    swap
    · exact sum_congr (by ext; simp) (fun _ _ => rfl)
    rw [← (Equiv.sumArrowEquivProdArrow X Y Bool).symm.sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro w _
    rw [← prod_mul_distrib]
    rfl

theorem partition (G : E → Prop) [DecidablePred G]
    (D : E → S × S) {W : X → S × S} {U : Y → S × S}
    (hf : Packet K (fun e : {i // G i} => D e.1) (fun _ : Unit => W))
    (hg : Packet K (fun e : {i // ¬ G i} => D e.1) (fun _ : Unit => U)) :
    Packet K D (fun _ : Unit => Sum.elim W U) :=
  (Rule.partition G D hf.rule hg.rule).packet

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
end

/-! # Orientation of individual wire demands -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
open scoped Classical

variable {F S E I : Type} [Field F] [Fintype S] [Fintype E] [Fintype I]
  {J : I → Type} [∀ i, Fintype (J i)] {D : E → S × S} {W : (i : I) → J i → S × S}

/-- A demand is an equality test, so its two legs can be exchanged. -/
theorem orient (h : Packet F D W) (t : E → Bool) :
    Packet F (fun e => if t e then (D e).swap else D e) W := by
  obtain ⟨f, loc, eval⟩ := h
  let p (x y : E → Bool) (e : E) := if t e then y e else x e
  have eq (x y : E → Bool) : p x y = p y x ↔ x = y := by
    refine ⟨fun he => funext fun e => ?_, fun he => by rw [he]⟩
    have := congrFun he e
    cases ht : t e
    · simpa only [p, ht, Bool.false_eq_true, ite_false] using this
    · simpa only [p, ht, ite_true] using this.symm
  refine ⟨fun i v x y => f i v (p x y) (p y x), ?_, fun x y => ?_⟩
  · intro i v x y u x' y' u' hx hy hu
    refine loc i v _ _ _ _ _ _ ?_ ?_ hu
    · intro e he
      cases ht : t e
      · simpa [p, ht] using hx e (by simp [ht, he])
      · simpa [p, ht] using hy e (by simp [ht, he])
    · intro e he
      cases ht : t e
      · simpa [p, ht] using hy e (by simp [ht, he])
      · simpa [p, ht] using hx e (by simp [ht, he])
  · simpa only [eq] using eval (p x y) (p y x)

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Rounds.Bins -/
/-!
# Transposing a stack of parallel ports

At each layer one bit of the copy address is exchanged with the
corresponding bit of the port address. The remaining bits record the
order inside the bundle. This gives bounded degree without requiring
adjacent original stations to have comparable arities.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Classical

variable {V : Type} {t : ℕ} (d : V → ℕ)

abbrev Node := (Σ v, Cell (d v)) × Fin (t + 1)

namespace Node

variable {d} (hd : ∀ v, d v ≤ t)

def address (k : ℕ) (v : V) (x : Cell t) (p : Cell (d v)) : Cell (d v) :=
  fun i => if i.val < k then p i else x (i.castLE (hd v))

def residue (k : ℕ) (v : V) (x : Cell t) (p : Cell (d v)) : Cell t :=
  fun i => if h : k ≤ i.val ∧ i.val < d v then p ⟨i.val, h.2⟩ else x i

theorem inject (k : ℕ) (v : V) {x y : Cell t} {p q : Cell (d v)}
    (h₁ : address hd k v x p = address hd k v y q)
    (h₂ : residue k v x p = residue k v y q) : x = y ∧ p = q := by
  constructor
  · funext i
    by_cases h : k ≤ i.val ∧ i.val < d v
    · simpa only [address, if_neg h.1.not_gt, Fin.castLE_mk, Fin.eta] using
        congrFun h₁ (⟨i, h.2⟩ : Fin (d v))
    · simpa [residue, h] using congrFun h₂ i
  · funext i
    by_cases h : i.val < k
    · simpa [address, h] using congrFun h₁ i
    · simpa [residue, not_lt.mp h] using congrFun h₂ (i.castLE (hd v))

def atLayer (k : Fin (t + 1)) (x : Cell t) (p : Σ v, Cell (d v)) : Node (t := t) d :=
  (⟨p.1, address hd k.val p.1 x p.2⟩, k)

def start (v : V) (x : Cell t) : Node (t := t) d := (⟨v, ancestor (hd v) x⟩, 0)

@[simp] theorem layer_zero (x : Cell t) (p : Σ v, Cell (d v)) :
    atLayer hd 0 x p = start hd p.1 x := rfl

@[simp] theorem layer_last (x : Cell t) (p : Σ v, Cell (d v)) :
    atLayer hd (Fin.last t) x p = (p, Fin.last t) := by
  have he : address hd t p.1 x p.2 = p.2 := by
    funext i; exact if_pos (i.isLt.trans_le (hd _))
  simp only [atLayer, Fin.val_last, he, Sigma.eta]

/-- At most one endpoint uses a given position and residual bit address. -/
theorem layer_inj {i j : Fin (t + 1)} {x y : Cell t} {p q : Σ v, Cell (d v)}
    (hp : atLayer hd i x p = atLayer hd j y q)
    (hr : residue i.val p.1 x p.2 = residue j.val q.1 y q.2) :
    i = j ∧ x = y ∧ p = q := by
  have hij : i = j := congrArg Prod.snd hp
  subst j
  rcases p with ⟨u, p⟩; rcases q with ⟨v, q⟩
  have huv : u = v := congrArg (fun z => z.1.1) hp
  subst v
  have h : address hd i u x p = address hd i u y q := by
    simpa [atLayer] using congrArg Prod.fst hp
  obtain ⟨rfl, rfl⟩ := inject hd i u h hr
  exact ⟨rfl, rfl, rfl⟩

-- Neighbours on adjacent layers can differ at only one coordinate.
def next (p : Node (t := t) d) (j : Fin (t + 1)) (b : ZMod 2) : Node (t := t) d :=
  (⟨p.1.1, fun i => if i.val = min p.2.val j.val then b else p.1.2 i⟩, j)

def links (p : Node (t := t) d) : Finset (Node (t := t) d) :=
  (Finset.univ.image (next p ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)) ∪
    (Finset.univ.image (next p ⟨min t (p.2.val + 1), by omega⟩))

theorem links_card (p : Node (t := t) d) : (links p).card ≤ 4 := by
  unfold links
  refine (Finset.card_union_le _ _).trans ?_
  have h (j) : (Finset.univ.image (next p j)).card ≤ 2 :=
    Finset.card_image_le.trans (by simp)
  exact Nat.add_le_add (h _) (h _)

theorem layer_link (i j : Fin (t + 1)) (hc : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (x : Cell t) (p : Σ v, Cell (d v)) : atLayer hd j x p ∈ links (atLayer hd i x p) := by
  let v := p.1
  let k := min i.val j.val
  let b := if h : k < d v then address hd j.val v x p.2 ⟨k, h⟩ else 0
  have hm : next (atLayer hd i x p) j b = atLayer hd j x p := by
    unfold next atLayer
    congr 2
    funext e
    change (if e.val = k then b else address hd i.val v x p.2 e) = address hd j.val v x p.2 e
    by_cases he : e.val = k
    · have hv : e.val < d v := e.isLt
      simp [he.symm, b, hv]
    · have : (e.val < i.val) = (e.val < j.val) := propext (by unfold k at he; omega)
      simp only [if_neg he, address, this]
  unfold links
  apply Finset.mem_union.mpr
  rcases hc with h|h
  · right
    have h' : min t ((atLayer hd i x p).2.val + 1) = j.val := by
      change min t (i.val + 1) = _; have := j.isLt; omega
    simp only [h', Fin.eta]
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hm⟩
  · left
    have h' : (atLayer hd i x p).2.val - 1 = j.val := by change i.val - 1 = _; omega
    simp only [h', Fin.eta]
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hm⟩

end Node
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# Packing stations without losing the square budget

At each cell place the next station in any slot of load at most
the final average bound. This avoids a separate case for large stations.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

theorem bins {A B : Type} [Fintype A] [Fintype B] (f : A → B) (l : A → ℝ)
    (D : ℕ) (T : ℝ) (hD : 0 < D) (hl : ∀ x, 0 ≤ l x) (hb : ∀ b, push f l b ≤ D * T) :
    ∃ s : A → Fin D, (∑ z, (push (fun x => (f x, s x)) l z) ^ 2) ≤
      (∑ x, l x ^ 2) + 2 * T * (∑ x, l x) := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let mass (S : Finset A) (s : A → Fin D) (z : B × Fin D) :=
    ∑ x ∈ S, if (f x, s x) = z then l x else 0
  have cap S s b : (∑ i, mass S s (b, i)) ≤ D * T := by
    unfold mass
    rw [sum_comm]
    simp only [Prod.mk.injEq, ite_and, sum_ite_irrel, sum_ite_eq, mem_univ, ite_true, sum_const_zero]
    refine le_trans ?_ (hb b)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => by
      split_ifs <;> first | exact hl x | exact le_rfl
  have aux (S : Finset A) : ∃ s, (∑ z, (mass S s z) ^ 2) ≤
      (∑ x ∈ S, l x ^ 2) + 2 * T * (∑ x ∈ S, l x) := by
    induction S using Finset.induction with
    | empty => exact ⟨fun _ => ⟨0, hD⟩, by simp [mass]⟩
    | @insert x S hx ih =>
      obtain ⟨s, hs⟩ := ih
      have he : (∑ i, mass S s (f x, i)) ≤ ∑ _i : Fin D, T := by simpa using cap S s (f x)
      obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty he
      let s' := Function.update s x i
      have eq z : mass (insert x S) s' z = (if (f x, i) = z then l x else 0) + mass S s z := by
        unfold mass
        rw [sum_insert hx, show s' x = i by simp [s']]
        congr 1
        apply sum_congr rfl
        intro y hy
        rw [show s' y = s y from Function.update_of_ne (show y ≠ x from fun e => hx (e ▸ hy)) _ _]
      have sq z : (mass (insert x S) s' z) ^ 2 ≤
          (if (f x, i) = z then l x ^ 2 + 2 * T * l x else 0) + (mass S s z) ^ 2 := by
        rw [eq]
        split_ifs with h
        · subst z
          nlinarith only [mul_le_mul_of_nonneg_right hi (hl x)]
        · simp
      refine ⟨s', ?_⟩
      have := sum_le_sum (s := univ) (fun z _ => sq z)
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at this
      rw [sum_insert hx, sum_insert hx]
      linarith
  obtain ⟨s, hs⟩ := aux univ
  refine ⟨s, ?_⟩
  have he z : push (fun x => (f x, s x)) l z = mass univ s z := by
    apply sum_congr rfl
    intro x _
    split_ifs <;> rfl
  simpa only [he] using hs

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# A bounded-degree host for an initial stack

The links along one station form a butterfly. On its last layer,
distinct original port addresses can each be joined to at most one
other address. This works also for parallel edges and loops.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Packing Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b) {h t : ℕ}

def dim (v : G.V) := Nat.clog 2 (G.arity v)

abbrev Site (t : ℕ) := Node (t := t) (dim G)

theorem card (t : ℕ) : Fintype.card (Site G t) ≤ 2 * G.cost * (t + 1) := by
  rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Diagram.cost, Finset.mul_sum]
  refine Nat.mul_le_mul_right _ (Finset.sum_le_sum (fun v _ => ?_))
  rw [card_cell, dim]
  by_cases h : G.arity v = 0
  · simp [h]
  · exact (Transcript.pow_clog_le_twice (Nat.pos_of_ne_zero h)).trans (by omega)

private def address (v : G.V) : G.Port v ↪ Cell (dim G v) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_sum, card_slots, card_slots, card_cell]
    exact Nat.le_pow_clog (by decide) _))

def port : G.End ↪ Σ v, Cell (dim G v) :=
  G.portEquiv.symm.toEmbedding.trans
    ⟨fun z => ⟨z.1, address G z.1 z.2⟩, by
      rintro ⟨v, p⟩ ⟨w, q⟩ he
      have hv : v = w := congrArg Sigma.fst he
      subst w
      have hp := (address G v).injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
      exact congrArg (Sigma.mk v) hp⟩

theorem station (e : G.End) : (port G e).1 = G.station e := by
  have := (G.station_port (G.portEquiv.symm e)).symm
  rwa [Equiv.apply_symm_apply] at this

def other : G.End → G.End
  | .inl (.inr e) => .inr (.inr e)
  | .inr (.inr e) => .inl (.inr e)
  | x => x

def peer (z : Site G t) : Site G t :=
  if h : ∃ e, port G e = z.1 then (port G (other G h.choose), z.2) else z

theorem peer_port (e : G.End) (i : Fin (t + 1)) :
    peer G (port G e, i) = (port G (other G e), i) := by
  have h : ∃ z, port G z = port G e := ⟨e, rfl⟩
  simp only [peer, dif_pos h, (port G).injective h.choose_spec]

-- Require mutual inclusion so the host is symmetric by construction.
def adjacent (z : Site G t) :=
  (insert (peer G z) (Node.links z)).filter fun w => z ∈ insert (peer G w) (Node.links w)

theorem adj_sym (v z : Site G t) (hv : z ∈ adjacent G v) : v ∈ adjacent G z := by
  simpa only [adjacent, Finset.mem_filter, and_comm] using hv

theorem adj_card (v : Site G t) : (adjacent G v).card ≤ 5 :=
  (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Node.links_card v) 1))

variable (bound : ∀ v, dim G v ≤ t)

def place (i : Fin (t + 1)) (x : Cell t) (e : G.End) : Site G t :=
  Node.atLayer bound i x (port G e)

theorem line (i j : Fin (t + 1)) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) (x : Cell t) (e : G.End) :
    place G bound j x e ∈ adjacent G (place G bound i x e) :=
  Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Node.layer_link bound i j h x _),
     Finset.mem_insert_of_mem (Node.layer_link bound j i h.symm x _)⟩

def endpoint {t : ℕ} (e : G.E) (k : ℕ) : G.End :=
  if k ≤ t then .inl (.inr e) else .inr (.inr e)

def level (t k : ℕ) : Fin (t + 1) := ⟨min k (2 * t + 1 - k), by omega⟩

def walk (k : ℕ) (x : Cell t) (e : G.E) : Site G t :=
  place G bound (level t k) x (endpoint (t := t) G e k)

theorem walk_start (x : Cell t) (e : G.E) :
    walk G bound 0 x e = Node.start bound (G.source e) x := by
  rw [walk, place, show level t 0 = 0 by ext; simp [level], Node.layer_zero, station]
  simp [endpoint, Diagram.station, Diagram.source]

theorem walk_end (x : Cell t) (e : G.E) :
    walk G bound (2 * t + 1) x e = Node.start bound (G.target e) x := by
  rw [walk, place, show level t (2 * t + 1) = 0 by ext; simp [level], Node.layer_zero, station]
  simp [endpoint, Diagram.station, Diagram.target, show ¬ 2 * t + 1 ≤ t by omega]

theorem walk_adj (x : Cell t) (e : G.E) (k : ℕ) (hk : k < 2 * t + 1) :
    walk G bound (k + 1) x e ∈ adjacent G (walk G bound k x e) := by
  rcases lt_trichotomy k t with h | he | h
  · unfold walk endpoint
    rw [if_pos (show k + 1 ≤ t by omega), if_pos h.le]
    exact line G bound _ _ (by left; dsimp [level]; omega) _ _
  · subst k
    have h₁ : level t t = Fin.last t := Fin.ext (by simp [level]; omega)
    have h₂ : level t (t + 1) = Fin.last t := Fin.ext (by simp [level]; omega)
    simp only [walk, h₁, h₂, endpoint, if_pos le_rfl, if_neg (show ¬t + 1 ≤ t by omega),
      place, Node.layer_last, adjacent, Finset.mem_filter, Finset.mem_insert, peer_port, other]
    simp
  · unfold walk endpoint
    rw [if_neg (show ¬ k + 1 ≤ t by omega), if_neg h.not_ge]
    exact line G bound _ _ (by right; dsimp [level]; omega) _ _

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

/-! # Bounding port occupancy in a stack -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Packing Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b) {t h : ℕ} (bound : ∀ v, dim G v ≤ t)

abbrev Index (t h : ℕ) := Cell t × Cell h
abbrev Task := Fin (t + 1) × Index t h × G.End

def atTask (e : Task G (t := t) (h := h)) : Site G t × Cell h :=
  (place G bound e.1 e.2.1.1 e.2.2, e.2.1.2)

private def rest (e : Task G (t := t) (h := h)) : Cell t :=
  Node.residue e.1.val (port G e.2.2).1 e.2.1.1 (port G e.2.2).2

private theorem unique_task {e f : Task G (t := t) (h := h)}
    (he : atTask G bound e = atTask G bound f) (hr : rest G e = rest G f) : e = f := by
  obtain ⟨h₁, h₂, h₃⟩ := Node.layer_inj bound (congrArg Prod.fst he) hr
  have h₄ := congrArg Prod.snd he
  exact Prod.ext h₁ (Prod.ext (Prod.ext h₂ h₄) ((port G).injective h₃))

theorem capacity {X : Type} [Fintype X] (f : X ↪ Task G (t := t) (h := h))
    (k : X → Site G t × Cell h) (eqn : ∀ x, atTask G bound (f x) = k x)
    (y : Site G t × Cell h) : Fintype.card {x // k x = y} ≤ 2 ^ t := by
  rw [← card_cell t]
  apply Fintype.card_le_of_injective (fun x : {x // k x = y} => rest G (f x))
  intro x z hr
  exact Subtype.ext (f.injective (unique_task G bound
    (by rw [eqn, eqn, x.property, z.property]) hr))

abbrev Channel := Fin (2 * t + 1) × Index t h × G.E

def route (j : ℕ) (e : Index t h × G.E) : Site G t × Cell h :=
  (walk G bound j e.1.1 e.2, e.1.2)

private def task (s : ℕ) (e : Channel G (t := t) (h := h)) : Task G (t := t) (h := h) :=
  (level t (e.1.val + s), e.2.1, endpoint (t := t) G e.2.2 (e.1.val + s))

private theorem task_inj (s : ℕ) (hs : s ≤ 1) :
    Function.Injective (task (t := t) (h := h) G s) := by
  rintro ⟨i, x, e⟩ ⟨j, y, f⟩ he
  have h₁ : min (i.val + s) (2 * t + 1 - (i.val + s)) = min (j.val + s) (2 * t + 1 - (j.val + s)) :=
    congrArg (fun z => z.1.val) he
  have h₂ : x = y := congrArg (fun z => z.2.1) he
  have h₃ : endpoint (t := t) G e (i.val + s) = endpoint (t := t) G f (j.val + s) :=
    congrArg (fun z => z.2.2) he
  by_cases hi : i.val + s ≤ t <;> by_cases hj : j.val + s ≤ t
  all_goals simp [endpoint, hi, hj] at h₃
  all_goals have : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  all_goals simp only [this, h₂, h₃]

theorem edge_capacity (s : ℕ) (hs : s ≤ 1) (y : Site G t × Cell h) :
    Fintype.card {e : Channel G (t := t) (h := h) // route G bound (e.1.val + s) e.2 = y} ≤ 2 ^ t :=
  capacity G bound ⟨_, task_inj G s hs⟩ _ (fun _ => rfl) y

def owner (p : Index t h × G.V) : Site G t × Cell h :=
  (Node.start bound p.2 p.1.1, p.1.2)

theorem exterior_capacity {n : ℕ} (c : Index t h ≃ Fin n) (y : Site G t × Cell h) :
    Fintype.card {i : slots (copies a n) // owner G bound ((G.replicate c).src.symm (.inl i)).1 = y}
      ≤ 2 ^ t ∧
    Fintype.card {i : slots (copies b n) // owner G bound ((G.replicate c).dst.symm (.inl i)).1 = y}
      ≤ 2 ^ t := by
  have aux (w : Wire) (f : slots w ↪ G.End) :
      Fintype.card {i : slots (copies w n) //
        owner G bound (c.symm (Diagonal.port w n i).1, G.station (f (Diagonal.port w n i).2)) = y}
        ≤ 2 ^ t := by
    let e : slots (copies w n) ↪ Task G (t := t) (h := h) :=
      ((Diagonal.port w n).toEmbedding.trans (c.symm.toEmbedding.prodMap f)).trans
        ⟨fun p => (0, p), fun _ _ h => congrArg Prod.snd h⟩
    refine capacity G bound e _ ?_ y
    intro i
    change (Node.atLayer bound 0 _ _, _) = _
    rw [Node.layer_zero, station]
    rfl
  exact ⟨aux a (Function.Embedding.inl.trans Function.Embedding.inl),
    aux b (Function.Embedding.inl.trans Function.Embedding.inr)⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

section
/-!
# The invariants at the boundary of each round

There is at most one station per occurrence. Empty hardware can carry
a scalar with zero charge. Positive charge covers the arity and has
a lower bound proportional to the current width.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset

structure Board (F : Type) (x y : Wire) (h : ℕ) where
  V : Type
  [fv : Fintype V]
  diagram : Diagram F x y
  place : diagram.V → V × Cell h
  one : Function.Injective place
  adj : V → Finset V
  sym : ∀ v z, z ∈ adj v → v ∈ adj z
  edge : ∀ e, let q := place (diagram.source e)
    let p := place (diagram.target e)
    p.2 = q.2 ∧ p.1 ∈ adj q.1
  charge : diagram.V → ℝ
  cover : ∀ v, diagram.arity v ≤ charge v

attribute [instance] Board.fv

namespace Board

variable {F : Type} {x y : Wire} {h : ℕ} (P : Board F x y h)

def seats := Fintype.card P.V * 2 ^ h

def Ready (g D T : ℕ) (L θ : ℝ) : Prop :=
  (∀ v, (P.adj v).card ≤ g) ∧
  (∑ v, P.charge v) ≤ L ∧ (∑ v, P.charge v ^ 2) ≤ L * T ∧
  ∀ v, P.charge v ≤ (D : ℝ) * T / 2 ∧ (P.charge v = 0 ∨ θ * T ≤ P.charge v)

end Board
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# The initial bounded-degree stack

Each original wire is replaced by a path between the appropriate
addresses. Contracting its vertices layer by layer gives an exact
power, with all external bits of every copy exposed.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Packing Classical

variable {F : Type} [Field F] {a b : Wire} (G : Diagram F a b) {t h n : ℕ}
    (bound : ∀ v, dim G v ≤ t) (c : Index t h ≃ Fin n)

private abbrev paths := Spectral.Packet.Rule.path F (route (h := h) G bound) (2 * t + 1)

omit [Field F] in
private theorem aligned :
    (G.replicate c).Aligned (fun _ : Unit => owner G bound) (fun _ => id)
      (fun e => (route G bound 0 e, route G bound (2 * t + 1) e)) := by
  rintro _ ⟨⟨x, y⟩, e⟩
  simp only [Diagram.source_replicate, Diagram.target_replicate, owner, route, id_eq,
    walk_start, walk_end, and_self]

abbrev diagram := (G.replicate c).replaced (paths G bound) (fun _ => owner G bound) (fun _ => id) ()

theorem eval : (diagram G bound c).eval = power G.eval n := by
  funext x y
  have he := (G.replicate c).eval_replaced (paths G bound)
    (fun _ => owner G bound) (fun _ => id) x y
  rw [Fintype.sum_unique, Diagram.eval_replicate] at he
  exact he

theorem linked (e : (diagram G bound c).E) :
    let p := (diagram G bound c).source e
    let q := (diagram G bound c).target e
    q.2 = p.2 ∧ q.1 ∈ adjacent G p.1 := by
  obtain ⟨⟨⟨k, x, w⟩, he⟩, rfl⟩ := ((G.replicate c).cutEdges (paths G bound) _ _ (aligned G bound c) ()).surjective e
  exact ⟨rfl, walk_adj G bound x.1 w _ k.isLt⟩

theorem arity (v : Site G t × Cell h) :
    (diagram G bound c).arity v ≤ 4 * 2 ^ t := by
  have hw := (G.replicate c).arity_replaced (paths G bound) _ _ (aligned G bound c) () v
  obtain ⟨hin, hout⟩ := exterior_capacity G bound c v
  have hs := edge_capacity G bound 0 (by decide) v
  have ht := edge_capacity G bound 1 le_rfl v
  have hy := Nat.add_le_add (Nat.add_le_add hin hout) (Nat.add_le_add hs ht)
  simp only [← Nat.card_eq_fintype_card, id_eq, add_zero] at hw hy
  refine hw.trans ?_
  refine hy.trans ?_
  omega

def board : Board F (copies a n) (copies b n) h where
  V := Site G t
  diagram := diagram G bound c
  place := id
  one := Function.injective_id
  adj := adjacent G
  sym := adj_sym G
  edge := linked G bound c
  charge _ := 4 * (2 : ℝ) ^ t
  cover := by
    intro v
    exact_mod_cast arity G bound c v

theorem ready {D : ℕ} {θ : ℝ} (hD : 8 ≤ D) (hθ : θ ≤ (4 : ℝ)) :
    (board G bound c).Ready 5 D (2 ^ t) (16 * (2 : ℝ) ^ t * (Fintype.card (Site G t) * 2 ^ h : ℕ)) θ := by
  have hv : Fintype.card (diagram G bound c).V = Fintype.card (Site G t) * 2 ^ h := by
    change Fintype.card (Site G t × Cell h) = _
    rw [Fintype.card_prod, card_cell]
  have hD' : 8 ≤ (D : ℝ) := by exact_mod_cast hD
  refine ⟨adj_card G, ?_, ?_, ?_⟩
  · change (∑ _ : (diagram G bound c).V, 4 * (2 : ℝ) ^ t) ≤ _
    rw [Finset.sum_const, Finset.card_univ, hv, nsmul_eq_mul, mul_comm]
    gcongr; norm_num
  · change (∑ _ : (diagram G bound c).V, (4 * (2 : ℝ) ^ t) ^ 2) ≤ _
    rw [Finset.sum_const, Finset.card_univ, hv, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · intro v
    change 4 * (2 : ℝ) ^ t ≤ _ ∧ (_ ∨ θ * _ ≤ 4 * (2 : ℝ) ^ t)
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact ⟨by rw [le_div_iff₀ (by norm_num)]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) t],
      Or.inr (mul_le_mul_of_nonneg_right hθ (by positivity))⟩

/-- The host cost per station is linear in its arity times the stack
address length. Its degree is bounded independently of that length. -/
theorem initial (G : Diagram F a b) (t h D : ℕ) (θ : ℝ)
    (hu : ∀ v, G.arity v ≤ 2 ^ t) (hD : 8 ≤ D) (hθ : θ ≤ 4) :
    ∃ P : Board F (copies a (2 ^ t * 2 ^ h)) (copies b (2 ^ t * 2 ^ h)) h,
      P.diagram.eval = power G.eval (2 ^ t * 2 ^ h) ∧
      Fintype.card P.V ≤ 2 * G.cost * (t + 1) ∧
      P.Ready 5 D (2 ^ t) (16 * (2 : ℝ) ^ t * P.seats) θ := by
  have bound (v) : dim G v ≤ t := (Nat.clog_le_iff_le_pow (by decide)).mpr (hu v)
  let c : Index t h ≃ Fin (2 ^ t * 2 ^ h) := Fintype.equivOfCardEq (by simp [Index, Cell])
  exact ⟨board G bound c, eval G bound c, card G t, ready G bound c hD hθ⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end


