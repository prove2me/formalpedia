-- Prove2me | solution 1 for LefebvreVariations.symmetric_group_seven_realizable
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T17:24:51.652466+00:00
-- url     : https://prove2.me/submissions/8a764ee7-2864-454c-872d-d6145c0cc594

import Mathlib
import Definitions.hex_f0.hex_e6.Def_InverseGalois_realizability

/-
The route follows the Mathlib archive file `Archive/Wiedijk100Theorems/AbelRuffini.lean`
(Thomas Browning, Apache 2.0), which treats the quintic `X⁵ − aX + b`: Eisenstein's criterion,
Rolle's theorem for the number of real roots, and `galActionHom_bijective_of_prime_degree'`.
-/

set_option autoImplicit false

open Polynomial

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

namespace S7Aux

/-- The septic `X⁷ + 2X⁵ − 10X⁴ − 26X³ + 36X² + 2X − 2`. -/
noncomputable def P (R : Type*) [CommRing R] : R[X] :=
  X ^ 7 + C 2 * X ^ 5 - C 10 * X ^ 4 - C 26 * X ^ 3 + C 36 * X ^ 2 + C 2 * X - C 2

theorem map_P {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : (P R).map f = P S := by
  simp [P, map_ofNat]

theorem natDegree_P (R : Type*) [CommRing R] [Nontrivial R] : (P R).natDegree = 7 := by
  unfold P
  compute_degree!

theorem monic_P (R : Type*) [CommRing R] [Nontrivial R] : (P R).Monic := by
  unfold P
  monicity!

theorem degree_P (R : Type*) [CommRing R] [Nontrivial R] : (P R).degree = ((7 : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (monic_P R).ne_zero, natDegree_P]

theorem irreducible_P : Irreducible (P ℚ) := by
  rw [← map_P (Int.castRingHom ℚ), ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast]
  on_goal 1 =>
    apply irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
    · rw [Ideal.span_singleton_prime (by norm_num)]
      exact Int.prime_two
    · rw [(monic_P ℤ).leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · intro n hn
      rw [Ideal.mem_span_singleton]
      rw [degree_P] at hn
      norm_cast at hn
      interval_cases n <;>
        simp [P, coeff_X_pow, coeff_X] <;> norm_num
    · rw [degree_P]
      decide
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp [P, coeff_X_pow, coeff_X]
  all_goals exact (monic_P ℤ).isPrimitive

/-- The fifth derivative. -/
theorem iterate_derivative_P :
    derivative (derivative (derivative (derivative (derivative (P ℚ))))) =
      C 2520 * X ^ 2 + C 240 := by
  unfold P
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X_pow,
    derivative_X, zero_mul, zero_add, mul_one, Nat.cast_ofNat, mul_zero, add_zero, sub_zero]
  ext n
  simp [coeff_X_pow, coeff_C, coeff_X]
  split_ifs <;> norm_num

theorem real_roots_P_le : Fintype.card ((P ℚ).rootSet ℝ) ≤ 5 := by
  have h1 := card_rootSet_le_derivative (P ℚ)
  have h2 := card_rootSet_le_derivative (derivative (P ℚ))
  have h3 := card_rootSet_le_derivative (derivative (derivative (P ℚ)))
  have h4 := card_rootSet_le_derivative (derivative (derivative (derivative (P ℚ))))
  have h5 := card_rootSet_le_derivative
    (derivative (derivative (derivative (derivative (P ℚ)))))
  have h0 : Fintype.card
      ((derivative (derivative (derivative (derivative (derivative (P ℚ)))))).rootSet ℝ) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨x, hx⟩
    rw [iterate_derivative_P, mem_rootSet] at hx
    obtain ⟨-, hx⟩ := hx
    simp at hx
    nlinarith [sq_nonneg x]
  omega

theorem aeval_P (x : ℝ) :
    aeval x (P ℚ) = x ^ 7 + 2 * x ^ 5 - 10 * x ^ 4 - 26 * x ^ 3 + 36 * x ^ 2 + 2 * x - 2 := by
  simp [P]

theorem real_roots_P_ge : 4 ≤ Fintype.card ((P ℚ).rootSet ℝ) := by
  have hne : P ℚ ≠ 0 := (monic_P ℚ).ne_zero
  let f : ℝ → ℝ := fun x => aeval x (P ℚ)
  have hc : ∀ s : Set ℝ, ContinuousOn f s := fun s => (P ℚ).continuousOn_aeval
  have fm2 : f (-2) = -6 := by simp only [f, aeval_P]; norm_num
  have fm1 : f (-1) = 45 := by simp only [f, aeval_P]; norm_num
  have f0 : f 0 = -2 := by simp only [f, aeval_P]; norm_num
  have f1 : f 1 = 3 := by simp only [f, aeval_P]; norm_num
  have f2 : f 2 = -30 := by simp only [f, aeval_P]; norm_num
  obtain ⟨x1, ⟨a1, b1⟩, r1⟩ := intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -1) (hc _)
    (show (0 : ℝ) ∈ Set.Ioo (f (-2)) (f (-1)) by rw [fm2, fm1]; constructor <;> norm_num)
  obtain ⟨x2, ⟨a2, b2⟩, r2⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 0) (hc _)
    (show (0 : ℝ) ∈ Set.Ioo (f 0) (f (-1)) by rw [f0, fm1]; constructor <;> norm_num)
  obtain ⟨x3, ⟨a3, b3⟩, r3⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) (hc _)
    (show (0 : ℝ) ∈ Set.Ioo (f 0) (f 1) by rw [f0, f1]; constructor <;> norm_num)
  obtain ⟨x4, ⟨a4, b4⟩, r4⟩ := intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 2) (hc _)
    (show (0 : ℝ) ∈ Set.Ioo (f 2) (f 1) by rw [f2, f1]; constructor <;> norm_num)
  have key : ↑({x1, x2, x3, x4} : Finset ℝ) ⊆ (P ℚ).rootSet ℝ := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rw [mem_rootSet_of_ne hne]
    rcases hx with rfl | rfl | rfl | rfl
    · exact r1
    · exact r2
    · exact r3
    · exact r4
  have h34 : x3 ∉ ({x4} : Finset ℝ) := by
    rw [Finset.mem_singleton]
    exact ne_of_lt (by linarith)
  have h2 : x2 ∉ ({x3, x4} : Finset ℝ) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> linarith
  have h1 : x1 ∉ ({x2, x3, x4} : Finset ℝ) := by
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> linarith
  have hcard : ({x1, x2, x3, x4} : Finset ℝ).card = 4 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h34, Finset.card_singleton]
  have hle := Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at hle
  omega

theorem separable_P : (P ℚ).Separable := irreducible_P.separable

theorem complex_roots_P : Fintype.card ((P ℚ).rootSet ℂ) = 7 := by
  have h := card_rootSet_eq_natDegree (K := ℂ) separable_P (IsAlgClosed.splits _)
  rw [h, natDegree_P]

theorem gal_P : Function.Bijective (Gal.galActionHom (P ℚ) ℂ) := by
  apply Gal.galActionHom_bijective_of_prime_degree' irreducible_P
  · rw [natDegree_P]
    norm_num
  · rw [complex_roots_P]
    have := real_roots_P_le
    omega
  · rw [complex_roots_P]
    have := real_roots_P_ge
    omega

end S7Aux

open S7Aux in
theorem solution :
    InverseGalois.IsRealizable ℚ (Equiv.Perm (Fin 7)) := by
  have hsep : (P ℚ).Separable := irreducible_P.separable
  let e1 : (P ℚ).Gal ≃* Equiv.Perm ((P ℚ).rootSet ℂ) := MulEquiv.ofBijective _ gal_P
  let e2 : (P ℚ).rootSet ℂ ≃ Fin 7 := Fintype.equivFinOfCardEq complex_roots_P
  have hsf : IsSplittingField ℚ (P ℚ).SplittingField (P ℚ) := IsSplittingField.splittingField (P ℚ)
  have hgal : IsGalois ℚ (P ℚ).SplittingField := IsGalois.of_separable_splitting_field hsep
  exact ⟨⟨{ L := (P ℚ).SplittingField
            to_field := inferInstance
            to_algebra := inferInstance
            to_isGalois := hgal
            iso := (e1.trans e2.permCongrHom).symm }⟩⟩


