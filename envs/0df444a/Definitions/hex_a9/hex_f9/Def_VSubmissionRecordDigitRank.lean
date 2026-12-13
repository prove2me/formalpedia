-- Prove2me | Definitions.hex_a9.hex_f9.Def_VSubmissionRecordDigitRank
-- name    : VSubmissionRecordDigitRank
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:19:52.57778+00:00
-- url     : https://prove2.me/theorems/a9f94878-1d8b-5644-b5df-e724a452dcdc
-- title:
--   Van der Waerden module Submission.Record.DigitRank
-- statement:
--   Module `Submission.Record.DigitRank` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Mathlib
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_b3.hex_d7.Def_VSubmissionRecordParameters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Algebraic core of digit-rank Lemmas A* and C*.
Adapted from `formal/Vdw/Digits.lean` in the supplied Arun research archive.
The coordinate-to-orbit and finite matrix coding steps are separate.
-/
namespace OAI.QuantitativeVanDerWaerden.DigitRank
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The source's first digit-form shift: `(S₁v)ₗ = vₗ₊₁`, truncated at
`D`. This is the coefficient vector multiplying the leading base-`q` digit
form in the two-digit identity. -/
noncomputable def shiftOne (D : ℕ) : (Fin D → ℚ) →ₗ[ℚ] (Fin D → ℚ) :=
  LinearMap.pi fun i =>
    if h : i.val + 1 < D then
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin D => ℚ) ⟨i.val + 1, h⟩)
    else 0

/-- The source's second digit-form shift: `(S₂v)ₗ = vₗ₊₂`, truncated at
`D`. -/
noncomputable def shiftTwo (D : ℕ) : (Fin D → ℚ) →ₗ[ℚ] (Fin D → ℚ) :=
  LinearMap.pi fun i =>
    if h : i.val + 2 < D then
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin D => ℚ) ⟨i.val + 2, h⟩)
    else 0

def shiftOneInt (D : ℕ) (v : Fin D → ℤ) : Fin D → ℤ := fun i =>
  if h : i.val + 1 < D then v ⟨i.val + 1, h⟩ else 0

def shiftTwoInt (D : ℕ) (v : Fin D → ℤ) : Fin D → ℤ := fun i =>
  if h : i.val + 2 < D then v ⟨i.val + 2, h⟩ else 0

/-- Reindexing the source's first shifted digit term gives the dot product
with the first truncated integer shift. -/
theorem shiftOneInt_weighted_digit_sum {D : ℕ} (v : Fin D → ℤ)
    (x : ℕ → ℝ) :
    (∑ i : Fin D, (v i : ℝ) *
      (if i.val = 0 then 0 else x (i.val - 1))) =
      ∑ i : Fin D, ((shiftOneInt D v i : ℤ) : ℝ) * x i.val := by
  classical
  let s : Finset (Fin D) := Finset.univ.filter (fun i => 0 < i.val)
  let t : Finset (Fin D) := Finset.univ.filter (fun i => i.val + 1 < D)
  have hL : (∑ i : Fin D, (v i : ℝ) *
      (if i.val = 0 then 0 else x (i.val - 1))) =
      ∑ i ∈ s, (v i : ℝ) * x (i.val - 1) := by
    simp [s, Finset.sum_filter, Nat.pos_iff_ne_zero]
  have hR : (∑ i : Fin D, ((shiftOneInt D v i : ℤ) : ℝ) * x i.val) =
      ∑ i ∈ t, (if h : i.val + 1 < D then (v ⟨i.val + 1, h⟩ : ℝ) else 0) * x i.val := by
    simp only [t, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hh : i.val + 1 < D <;> simp [shiftOneInt, hh]
  rw [hL, hR]
  let f : ∀ i : Fin D, i ∈ s → Fin D := fun i hi => ⟨i.val - 1, by
    have hp := (Finset.mem_filter.mp hi).2
    omega⟩
  let g : ∀ l : Fin D, l ∈ t → Fin D := fun l hl => ⟨l.val + 1, by
    have hp := (Finset.mem_filter.mp hl).2
    omega⟩
  refine Finset.sum_bij' f g ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hp := (Finset.mem_filter.mp hi).2
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
    change (f i hi).val + 1 < D
    have hval : (f i hi).val + 1 = i.val := by dsimp [f]; omega
    rw [hval]
    exact i.isLt
  · intro l hl
    have hp := (Finset.mem_filter.mp hl).2
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    change 0 < (g l hl).val
    dsimp [g]
    omega
  · intro i hi
    apply Fin.ext
    dsimp [f, g]
    have hp := (Finset.mem_filter.mp hi).2
    omega
  · intro l hl
    apply Fin.ext
    dsimp [f, g]
  · intro i hi
    have hp := (Finset.mem_filter.mp hi).2
    dsimp [f, g]
    have hval : i.val - 1 + 1 = i.val := by omega
    have hlt : i.val - 1 + 1 < D := by omega
    simp [hval]

/-- Reindexing the source's second shifted digit term gives the dot product
with the second truncated integer shift. -/
theorem shiftTwoInt_weighted_digit_sum {D : ℕ} (v : Fin D → ℤ)
    (x : ℕ → ℝ) :
    (∑ i : Fin D, (v i : ℝ) *
      (if i.val < 2 then 0 else x (i.val - 2))) =
      ∑ i : Fin D, ((shiftTwoInt D v i : ℤ) : ℝ) * x i.val := by
  classical
  let s : Finset (Fin D) := Finset.univ.filter (fun i => 2 ≤ i.val)
  let t : Finset (Fin D) := Finset.univ.filter (fun i => i.val + 2 < D)
  have hL : (∑ i : Fin D, (v i : ℝ) *
      (if i.val < 2 then 0 else x (i.val - 2))) =
      ∑ i ∈ s, (v i : ℝ) * x (i.val - 2) := by
    simp only [s, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : 2 ≤ i.val <;> simp [h] <;> omega
  have hR : (∑ i : Fin D, ((shiftTwoInt D v i : ℤ) : ℝ) * x i.val) =
      ∑ i ∈ t, (if h : i.val + 2 < D then (v ⟨i.val + 2, h⟩ : ℝ) else 0) * x i.val := by
    simp only [t, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hh : i.val + 2 < D <;> simp [shiftTwoInt, hh]
  rw [hL, hR]
  let f : ∀ i : Fin D, i ∈ s → Fin D := fun i hi => ⟨i.val - 2, by
    have hp := (Finset.mem_filter.mp hi).2
    omega⟩
  let g : ∀ l : Fin D, l ∈ t → Fin D := fun l hl => ⟨l.val + 2, by
    have hp := (Finset.mem_filter.mp hl).2
    omega⟩
  refine Finset.sum_bij' f g ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hp := (Finset.mem_filter.mp hi).2
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
    change (f i hi).val + 2 < D
    have hval : (f i hi).val + 2 = i.val := by dsimp [f]; omega
    rw [hval]
    exact i.isLt
  · intro l hl
    have hp := (Finset.mem_filter.mp hl).2
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    change 2 ≤ (g l hl).val
    dsimp [g]
    omega
  · intro i hi
    apply Fin.ext
    dsimp [f, g]
    have hp := (Finset.mem_filter.mp hi).2
    omega
  · intro l hl
    apply Fin.ext
    dsimp [f, g]
    have hp := (Finset.mem_filter.mp hl).2
    omega
  · intro i hi
    have hp := (Finset.mem_filter.mp hi).2
    dsimp [f, g]
    have hval : i.val - 2 + 2 = i.val := by omega
    have hlt : i.val - 2 + 2 < D := by omega
    simp [hval]

/-- Reindex both leading terms in the source's two-digit expansion. The
remaining coordinate tail is intentionally excluded; it is handled by the
carry-span factorization in `OneNinthRankedFlipCover`. -/
theorem source_two_leading_digits_reindex {D : ℕ} (q : ℝ)
    (v : Fin D → ℤ) (digits : ℕ → ℤ) :
    (∑ i : Fin D, (v i : ℝ) *
      (if i.val = 0 then 0 else
        q * (digits (i.val - 1) : ℝ) +
          if i.val = 1 then 0 else (digits (i.val - 2) : ℝ))) =
      q * (∑ i : Fin D,
        ((shiftOneInt D v i : ℤ) : ℝ) * (digits i.val : ℝ)) +
        ∑ i : Fin D,
          ((shiftTwoInt D v i : ℤ) : ℝ) * (digits i.val : ℝ) := by
  calc
    _ = q * (∑ i : Fin D, (v i : ℝ) *
          (if i.val = 0 then 0 else (digits (i.val - 1) : ℝ))) +
        ∑ i : Fin D, (v i : ℝ) *
          (if i.val < 2 then 0 else (digits (i.val - 2) : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h0 : i.val = 0
      · simp [h0]
      · by_cases h1 : i.val = 1
        · simp [h1]
          ring
        · have hge : 2 ≤ i.val := by omega
          have hnle : ¬ i.val ≤ 1 := by omega
          simp [h0, h1, hnle]
          ring
    _ = q * (∑ i : Fin D,
          ((shiftOneInt D v i : ℤ) : ℝ) * (digits i.val : ℝ)) +
        ∑ i : Fin D,
          ((shiftTwoInt D v i : ℤ) : ℝ) * (digits i.val : ℝ) := by
      rw [shiftOneInt_weighted_digit_sum (v := v)
        (x := fun n => (digits n : ℝ)),
        shiftTwoInt_weighted_digit_sum (v := v)
          (x := fun n => (digits n : ℝ))]

/-- Coordinate form of the first truncated digit shift. -/
theorem shiftOne_apply {D : ℕ} (v : Fin D → ℚ) (i : Fin D) :
    shiftOne D v i = if h : i.val + 1 < D then v ⟨i.val + 1, h⟩ else 0 := by
  rw [shiftOne, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- Coordinate form of the second truncated digit shift. -/
theorem shiftTwo_apply {D : ℕ} (v : Fin D → ℚ) (i : Fin D) :
    shiftTwo D v i = if h : i.val + 2 < D then v ⟨i.val + 2, h⟩ else 0 := by
  rw [shiftTwo, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- Integer digit shifts commute with the embedding into rational vectors. -/
theorem shiftOne_cast_int {D : ℕ} (v : Fin D → ℤ) :
    shiftOne D (fun i => (v i : ℚ)) = fun i => ((shiftOneInt D v i : ℤ) : ℚ) := by
  funext i
  rw [shiftOne_apply, shiftOneInt]
  split_ifs <;> simp

theorem shiftTwo_cast_int {D : ℕ} (v : Fin D → ℤ) :
    shiftTwo D (fun i => (v i : ℚ)) = fun i => ((shiftTwoInt D v i : ℤ) : ℚ) := by
  funext i
  rw [shiftTwo_apply, shiftTwoInt]
  split_ifs <;> simp

theorem shiftOneInt_abs_le {D h : ℕ} (v : Fin D → ℤ)
    (hv : ∀ i, |v i| ≤ (h : ℤ)) (i : Fin D) :
    |shiftOneInt D v i| ≤ (h : ℤ) := by
  simp only [shiftOneInt]
  split_ifs with hi
  · exact hv ⟨i.val + 1, hi⟩
  · simp

theorem shiftTwoInt_abs_le {D h : ℕ} (v : Fin D → ℤ)
    (hv : ∀ i, |v i| ≤ (h : ℤ)) (i : Fin D) :
    |shiftTwoInt D v i| ≤ (h : ℤ) := by
  simp only [shiftTwoInt]
  split_ifs with hi
  · exact hv ⟨i.val + 2, hi⟩
  · simp

theorem eq_of_firstCoord_eq_shiftOneInt_eq {D : ℕ} (hD : 0 < D)
    {x y : Fin D → ℤ} (h0 : x ⟨0, hD⟩ = y ⟨0, hD⟩)
    (hshift : shiftOneInt D x = shiftOneInt D y) : x = y := by
  funext i
  by_cases hi : i.val = 0
  · have heq : i = ⟨0, hD⟩ := Fin.ext hi
    rw [heq]
    exact h0
  · let j : Fin D := ⟨i.val - 1, by omega⟩
    have hji : j.val + 1 = i.val := by dsimp [j]; omega
    have hlt : j.val + 1 < D := by rw [hji]; exact i.isLt
    have hidx : (⟨j.val + 1, hlt⟩ : Fin D) = i := Fin.ext hji
    have hj := congrFun hshift j
    have hval : x ⟨j.val + 1, hlt⟩ = y ⟨j.val + 1, hlt⟩ := by
      simpa [shiftOneInt, hlt] using hj
    simpa [hidx] using hval

/-- Applying the first truncated shift twice gives the second truncated
shift. This exposes the nesting of the two digit forms. -/
theorem shiftTwo_eq_shiftOne_sq (D : ℕ) :
    shiftTwo D = (shiftOne D).comp (shiftOne D) := by
  apply LinearMap.ext
  intro v
  funext i
  change shiftTwo D v i = shiftOne D (shiftOne D v) i
  simp only [shiftTwo_apply, shiftOne_apply]
  by_cases h : i.val + 2 < D
  · have h₁ : i.val + 1 < D := by omega
    simp [h, h₁]
  · simp [h]

/-- The first shift is injective on any subspace whose vectors vanish at
coordinate zero. The only ambient information lost by `shiftOne` is that
initial coordinate; this condition therefore recovers the carry dimension
from the first digit form alone. -/
theorem shiftOne_injective_on_zeroCoord {D : ℕ} (hD : 0 < D)
    (V : Submodule ℚ (Fin D → ℚ))
    (hV : ∀ v ∈ V, v ⟨0, hD⟩ = 0) :
    Function.Injective (fun v : V => shiftOne D (v : Fin D → ℚ)) := by
  intro x y hxy
  apply Subtype.ext
  funext i
  by_cases hi : i.val = 0
  · have hx := hV x x.property
    have hy := hV y y.property
    have hi' : i = ⟨0, hD⟩ := Fin.ext hi
    rw [hi']
    exact hx.trans hy.symm
  · let j : Fin D := ⟨i.val - 1, by omega⟩
    have hji : j.val + 1 = i.val := by dsimp [j]; omega
    have hlt : j.val + 1 < D := by rw [hji]; exact i.isLt
    have hidx : (⟨j.val + 1, hlt⟩ : Fin D) = i := Fin.ext hji
    have hj := congrFun hxy j
    have hj' : x.val ⟨j.val + 1, hlt⟩ = y.val ⟨j.val + 1, hlt⟩ := by
      simpa [shiftOne_apply, hlt] using hj
    simpa [hidx] using hj'

/-- The subspace generated by the first two shifted copies of a carry space. -/
noncomputable def shiftedCarrySpace {D : ℕ} (V : Submodule ℚ (Fin D → ℚ)) :
    Submodule ℚ (Fin D → ℚ) := (V.map (shiftOne D)) ⊔ (V.map (shiftTwo D))

/-- The two leading coefficient vectors generated by any vector in a carry
space combine into its two-shifted carry space, with the base as a rational
scalar. -/
theorem source_leading_coeff_mem_shiftedCarrySpace {D : ℕ}
    (V : Submodule ℚ (Fin D → ℚ)) (v : Fin D → ℚ) (hv : v ∈ V) (q : ℕ) :
    (q : ℚ) • shiftOne D v + shiftTwo D v ∈ shiftedCarrySpace V := by
  have h₁ : shiftOne D v ∈ shiftedCarrySpace V := by
    change shiftOne D v ∈ V.map (shiftOne D) ⊔ V.map (shiftTwo D)
    have hmem : shiftOne D v ∈ V.map (shiftOne D) := ⟨v, hv, rfl⟩
    exact (le_sup_left : V.map (shiftOne D) ≤
      V.map (shiftOne D) ⊔ V.map (shiftTwo D)) hmem
  have h₂ : shiftTwo D v ∈ shiftedCarrySpace V := by
    change shiftTwo D v ∈ V.map (shiftOne D) ⊔ V.map (shiftTwo D)
    have hmem : shiftTwo D v ∈ V.map (shiftTwo D) := ⟨v, hv, rfl⟩
    exact (le_sup_right : V.map (shiftTwo D) ≤
      V.map (shiftOne D) ⊔ V.map (shiftTwo D)) hmem
  exact Submodule.add_mem (shiftedCarrySpace V)
    (Submodule.smul_mem (shiftedCarrySpace V) _ h₁) h₂

/-- The exact source leading-digit expression is the dot product of the
rational shifted-carry coefficient vector with the balanced digit vector. -/
theorem source_two_leading_digits_eq_shifted_dotProduct {D : ℕ}
    (q : ℕ) (v : Fin D → ℤ) (digits : ℕ → ℤ) :
    (∑ i : Fin D, (v i : ℝ) *
      (if i.val = 0 then 0 else
        (q : ℝ) * (digits (i.val - 1) : ℝ) +
          if i.val = 1 then 0 else (digits (i.val - 2) : ℝ))) =
      ∑ i : Fin D,
        ((((q : ℚ) • shiftOne D (fun i => (v i : ℚ)) +
          shiftTwo D (fun i => (v i : ℚ))) i : ℚ) : ℝ) *
          (digits i.val : ℝ) := by
  calc
    _ = (q : ℝ) * (∑ i : Fin D,
          ((shiftOneInt D v i : ℤ) : ℝ) * (digits i.val : ℝ)) +
        ∑ i : Fin D,
          ((shiftTwoInt D v i : ℤ) : ℝ) * (digits i.val : ℝ) :=
      source_two_leading_digits_reindex (q : ℝ) v digits
    _ = ∑ i : Fin D,
        ((((q : ℚ) • shiftOne D (fun i => (v i : ℚ)) +
          shiftTwo D (fun i => (v i : ℚ))) i : ℚ) : ℝ) *
          (digits i.val : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [shiftOne_cast_int, shiftTwo_cast_int]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring

/-- A real evaluation of a rational coefficient vector factors through any
finite family of integer forms spanning its rational subspace. -/
theorem real_dotProduct_factors_through_integer_forms
    {D m : ℕ} {V : Submodule ℚ (Fin D → ℚ)}
    (forms : Fin m → Fin D → ℤ)
    (hspan : Submodule.span ℚ
      (Set.range fun r : Fin m => fun i => (forms r i : ℚ)) = V)
    {v : Fin D → ℚ} (hv : v ∈ V) (x : Fin D → ℝ) :
    ∃ c : Fin m → ℝ,
      (∑ i, (v i : ℝ) * x i) =
        ∑ r, c r * ∑ i, (forms r i : ℝ) * x i := by
  have hmem : v ∈ Submodule.span ℚ
      (Set.range fun r : Fin m => fun i => (forms r i : ℚ)) := by
    rw [hspan]
    exact hv
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨fun r => (c r : ℝ), ?_⟩
  calc
    (∑ i, (v i : ℝ) * x i) =
        ∑ i, (∑ r, (c r : ℝ) * (forms r i : ℝ)) * x i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hcoeff := congrFun hc i
      have hcoeffQ : v i = ∑ r, c r * (forms r i : ℚ) := by
        simpa [smul_eq_mul] using hcoeff.symm
      have hcoeffR : (v i : ℝ) =
          ∑ r, (c r : ℝ) * (forms r i : ℝ) := by exact_mod_cast hcoeffQ
      rw [hcoeffR]
    _ = ∑ i, ∑ r, (c r : ℝ) * ((forms r i : ℝ) * x i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ = ∑ r, ∑ i, (c r : ℝ) * ((forms r i : ℝ) * x i) := Finset.sum_comm
    _ = ∑ r, (c r : ℝ) * ∑ i, (forms r i : ℝ) * x i := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mul_sum]

/-- A vector in a rational span has fixed coefficients in the spanning
integer forms, before choosing the vector on which those forms are evaluated. -/
theorem exists_real_coefficients_for_integer_span
    {D m : ℕ} {V : Submodule ℚ (Fin D → ℚ)}
    (forms : Fin m → Fin D → ℤ)
    (hspan : Submodule.span ℚ
      (Set.range fun r : Fin m => fun i => (forms r i : ℚ)) = V)
    {v : Fin D → ℚ} (hv : v ∈ V) :
    ∃ c : Fin m → ℝ, ∀ i,
      (v i : ℝ) = ∑ r, c r * (forms r i : ℝ) := by
  have hmem : v ∈ Submodule.span ℚ
      (Set.range fun r : Fin m => fun i => (forms r i : ℚ)) := by
    rw [hspan]
    exact hv
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨fun r => (c r : ℝ), ?_⟩
  intro i
  have hcoeff := congrFun hc i
  have hcoeffQ : v i = ∑ r, c r * (forms r i : ℚ) := by
    simpa [smul_eq_mul] using hcoeff.symm
  have hcoeffR : (v i : ℝ) =
      ∑ r, (c r : ℝ) * (forms r i : ℝ) := by exact_mod_cast hcoeffQ
  simpa using hcoeffR

/-- Pointwise span coefficients commute with a finite real dot product. -/
theorem real_dotProduct_eq_of_pointwise_coefficients
    {D m : ℕ} (forms : Fin m → Fin D → ℤ)
    (v : Fin D → ℚ) (c : Fin m → ℝ)
    (hc : ∀ i, (v i : ℝ) = ∑ r, c r * (forms r i : ℝ))
    (x : Fin D → ℝ) :
    (∑ i, (v i : ℝ) * x i) =
      ∑ r, c r * ∑ i, (forms r i : ℝ) * x i := by
  calc
    (∑ i, (v i : ℝ) * x i) =
        ∑ i, (∑ r, c r * (forms r i : ℝ)) * x i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hc i]
    _ = ∑ i, ∑ r, c r * ((forms r i : ℝ) * x i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro r hr
          ring
    _ = ∑ r, ∑ i, c r * ((forms r i : ℝ) * x i) := Finset.sum_comm
    _ = ∑ r, c r * ∑ i, (forms r i : ℝ) * x i := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [Finset.mul_sum]

/-- The actual two-leading-digit evaluation factors through any integer
projection code spanning its shifted carry space. -/
theorem source_two_leading_digits_factor_through_projection_code
    {D m : ℕ} (V : Submodule ℚ (Fin D → ℚ))
    (forms : Fin m → Fin D → ℤ)
    (hspan : Submodule.span ℚ
      (Set.range fun r : Fin m => fun i => (forms r i : ℚ)) =
        shiftedCarrySpace V)
    {v : Fin D → ℤ} (hv : (fun i => (v i : ℚ)) ∈ V)
    (q : ℕ) (digits : ℕ → ℤ) :
    ∃ c : Fin m → ℝ,
      (∑ i : Fin D, (v i : ℝ) *
        (if i.val = 0 then 0 else
          (q : ℝ) * (digits (i.val - 1) : ℝ) +
            if i.val = 1 then 0 else (digits (i.val - 2) : ℝ))) =
      ∑ r, c r * ∑ i : Fin D, (forms r i : ℝ) * (digits i.val : ℝ) := by
  let combined : Fin D → ℚ :=
    (q : ℚ) • shiftOne D (fun i => (v i : ℚ)) +
      shiftTwo D (fun i => (v i : ℚ))
  have hcombined : combined ∈ shiftedCarrySpace V :=
    source_leading_coeff_mem_shiftedCarrySpace V _ hv q
  obtain ⟨c, hc⟩ := real_dotProduct_factors_through_integer_forms
    forms hspan hcombined (fun i => (digits i.val : ℝ))
  refine ⟨c, ?_⟩
  rw [source_two_leading_digits_eq_shifted_dotProduct]
  exact hc

/-- Compose the two source-indexed digit channels with the two projection
codes: leading digits factor through a spanning code for the shifted carry
space, while the remaining balanced-coordinate tail factors through a code
spanning the carry space itself. This is the algebraic signature needed by
the actual heavy-return certificate count. -/
theorem source_two_digit_channels_factor_through_projection_codes
    {D m₁ m₂ : ℕ} (V : Submodule ℚ (Fin D → ℚ))
    (forms₁ : Fin m₁ → Fin D → ℤ)
    (hspan₁ : Submodule.span ℚ
      (Set.range fun r : Fin m₁ => fun i => (forms₁ r i : ℚ)) =
        shiftedCarrySpace V)
    (forms₂ : Fin m₂ → Fin D → ℤ)
    (hspan₂ : Submodule.span ℚ
      (Set.range fun r : Fin m₂ => fun i => (forms₂ r i : ℚ)) = V)
    {v : Fin D → ℤ} (hv : (fun i => (v i : ℚ)) ∈ V)
    (q : ℕ) (digits : ℕ → ℤ) (tail : Fin D → ℝ) :
    ∃ c₁ : Fin m₁ → ℝ, ∃ c₂ : Fin m₂ → ℝ,
      (∑ i : Fin D, (v i : ℝ) *
        (if i.val = 0 then 0 else
          (q : ℝ) * (digits (i.val - 1) : ℝ) +
            if i.val = 1 then 0 else (digits (i.val - 2) : ℝ))) =
        ∑ r, c₁ r * ∑ i : Fin D, (forms₁ r i : ℝ) * (digits i.val : ℝ) ∧
      (∑ i : Fin D, (v i : ℝ) * tail i) =
        ∑ r, c₂ r * ∑ i : Fin D, (forms₂ r i : ℝ) * tail i := by
  obtain ⟨c₁, h₁⟩ := source_two_leading_digits_factor_through_projection_code
    V forms₁ hspan₁ hv q digits
  obtain ⟨c₂, h₂⟩ := real_dotProduct_factors_through_integer_forms
    forms₂ hspan₂ hv tail
  exact ⟨c₁, c₂, h₁, h₂⟩

/-- The two channel coefficients can be chosen once from the span data, so
all digit words and all tail evaluations factor through the same paired
projection code. -/
theorem source_two_digit_channels_fixed_projection_coefficients
    {D m₁ m₂ : ℕ} (V : Submodule ℚ (Fin D → ℚ))
    (forms₁ : Fin m₁ → Fin D → ℤ)
    (hspan₁ : Submodule.span ℚ
      (Set.range fun r : Fin m₁ => fun i => (forms₁ r i : ℚ)) =
        shiftedCarrySpace V)
    (forms₂ : Fin m₂ → Fin D → ℤ)
    (hspan₂ : Submodule.span ℚ
      (Set.range fun r : Fin m₂ => fun i => (forms₂ r i : ℚ)) = V)
    {v : Fin D → ℤ} (hv : (fun i => (v i : ℚ)) ∈ V)
    (q : ℕ) :
    ∃ c₁ : Fin m₁ → ℝ, ∃ c₂ : Fin m₂ → ℝ, ∀ digits : ℕ → ℤ,
      ∀ tail : Fin D → ℝ,
        (∑ i : Fin D, (v i : ℝ) *
          (if i.val = 0 then 0 else
            (q : ℝ) * (digits (i.val - 1) : ℝ) +
              if i.val = 1 then 0 else (digits (i.val - 2) : ℝ))) =
          ∑ r, c₁ r * ∑ i : Fin D, (forms₁ r i : ℝ) * (digits i.val : ℝ) ∧
        (∑ i : Fin D, (v i : ℝ) * tail i) =
          ∑ r, c₂ r * ∑ i : Fin D, (forms₂ r i : ℝ) * tail i := by
  let combined : Fin D → ℚ :=
    (q : ℚ) • shiftOne D (fun i => (v i : ℚ)) +
      shiftTwo D (fun i => (v i : ℚ))
  have hcombined : combined ∈ shiftedCarrySpace V :=
    source_leading_coeff_mem_shiftedCarrySpace V _ hv q
  obtain ⟨c₁, hc₁⟩ := exists_real_coefficients_for_integer_span
    forms₁ hspan₁ hcombined
  obtain ⟨c₂, hc₂⟩ := exists_real_coefficients_for_integer_span
    forms₂ hspan₂ hv
  refine ⟨c₁, c₂, ?_⟩
  intro digits tail
  constructor
  · rw [source_two_leading_digits_eq_shifted_dotProduct]
    exact real_dotProduct_eq_of_pointwise_coefficients forms₁ combined c₁ hc₁
      (fun i => (digits i.val : ℝ))
  · exact real_dotProduct_eq_of_pointwise_coefficients forms₂
      (fun i => (v i : ℚ)) c₂ hc₂ tail

/-- Equality of the paired integer-form projection codes forces equality of
both source digit-channel evaluations for a fixed carry vector. This turns
the algebraic factorization into a genuine determination statement. -/
theorem source_two_digit_channels_determined_by_projection_codes
    {D m₁ m₂ : ℕ} (V : Submodule ℚ (Fin D → ℚ))
    (forms₁ : Fin m₁ → Fin D → ℤ)
    (hspan₁ : Submodule.span ℚ
      (Set.range fun r : Fin m₁ => fun i => (forms₁ r i : ℚ)) =
        shiftedCarrySpace V)
    (forms₂ : Fin m₂ → Fin D → ℤ)
    (hspan₂ : Submodule.span ℚ
      (Set.range fun r : Fin m₂ => fun i => (forms₂ r i : ℚ)) = V)
    {v : Fin D → ℤ} (hv : (fun i => (v i : ℚ)) ∈ V)
    (q : ℕ) (digits₁ digits₂ : ℕ → ℤ) (tail₁ tail₂ : Fin D → ℝ)
    (hcode₁ : ∀ r, (∑ i, (forms₁ r i : ℝ) * (digits₁ i.val : ℝ)) =
      ∑ i, (forms₁ r i : ℝ) * (digits₂ i.val : ℝ))
    (hcode₂ : ∀ r, (∑ i, (forms₂ r i : ℝ) * tail₁ i) =
      ∑ i, (forms₂ r i : ℝ) * tail₂ i) :
    (∑ i : Fin D, (v i : ℝ) *
      (if i.val = 0 then 0 else
        (q : ℝ) * (digits₁ (i.val - 1) : ℝ) +
          if i.val = 1 then 0 else (digits₁ (i.val - 2) : ℝ))) =
    (∑ i : Fin D, (v i : ℝ) *
      (if i.val = 0 then 0 else
        (q : ℝ) * (digits₂ (i.val - 1) : ℝ) +
          if i.val = 1 then 0 else (digits₂ (i.val - 2) : ℝ))) ∧
    (∑ i : Fin D, (v i : ℝ) * tail₁ i) =
      ∑ i : Fin D, (v i : ℝ) * tail₂ i := by
  obtain ⟨c₁, c₂, hfactor⟩ :=
    source_two_digit_channels_fixed_projection_coefficients
      V forms₁ hspan₁ forms₂ hspan₂ hv q
  obtain ⟨hleading₁, htail₁⟩ := hfactor digits₁ tail₁
  obtain ⟨hleading₂, htail₂⟩ := hfactor digits₂ tail₂
  constructor
  · calc
      _ = ∑ r, c₁ r * ∑ i, (forms₁ r i : ℝ) * (digits₁ i.val : ℝ) := hleading₁
      _ = ∑ r, c₁ r * ∑ i, (forms₁ r i : ℝ) * (digits₂ i.val : ℝ) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [hcode₁ r]
      _ = _ := hleading₂.symm
  · calc
      _ = ∑ r, c₂ r * ∑ i, (forms₂ r i : ℝ) * tail₁ i := htail₁
      _ = ∑ r, c₂ r * ∑ i, (forms₂ r i : ℝ) * tail₂ i := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [hcode₂ r]
      _ = _ := htail₂.symm

/-- When the initial digit coordinate vanishes on the carry space, its
ordinary dimension is bounded by its digit rank. This is the geometric
hypothesis needed to recover the source's `ρ ≤ R` inequality from the first
truncated digit form. -/
theorem finrank_le_shiftedCarrySpace_of_zeroCoord {D : ℕ} (hD : 0 < D)
    (V : Submodule ℚ (Fin D → ℚ))
    (hV : ∀ v ∈ V, v ⟨0, hD⟩ = 0) :
    Module.finrank ℚ V ≤ Module.finrank ℚ (shiftedCarrySpace V) := by
  let f : V →ₗ[ℚ] (Fin D → ℚ) := (shiftOne D).comp V.subtype
  have hf : Function.Injective f := by
    intro x y hxy
    exact shiftOne_injective_on_zeroCoord hD V hV hxy
  have hrange : LinearMap.range f = V.map (shiftOne D) := by
    ext z
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.1, x.2, hx⟩
    · rintro ⟨x, hx, hzx⟩
      exact ⟨⟨x, hx⟩, hzx⟩
  have hle : V.map (shiftOne D) ≤ shiftedCarrySpace V := by
    dsimp [shiftedCarrySpace]
    exact le_sup_left
  change Module.finrank ℚ V ≤ Module.finrank ℚ (shiftedCarrySpace V)
  calc
    Module.finrank ℚ V = Module.finrank ℚ (LinearMap.range f) := by
      rw [LinearMap.finrank_range_of_inj hf]
    _ = Module.finrank ℚ (V.map (shiftOne D)) := by rw [hrange]
    _ ≤ Module.finrank ℚ (shiftedCarrySpace V) := Submodule.finrank_mono hle

/-- In general, the first truncated shift loses at most its initial
coordinate. Consequently digit rank is at least carry dimension minus one,
without any extra geometric hypothesis. -/
theorem finrank_le_shiftedCarrySpace_add_one {D : ℕ} (hD : 0 < D)
    (V : Submodule ℚ (Fin D → ℚ)) :
    Module.finrank ℚ V ≤ Module.finrank ℚ (shiftedCarrySpace V) + 1 := by
  let f : V →ₗ[ℚ] (Fin D → ℚ) := (shiftOne D).comp V.subtype
  let e0 : Fin D := ⟨0, hD⟩
  let proj0 : (Fin D → ℚ) →ₗ[ℚ] ℚ :=
    LinearMap.proj (R := ℚ) (φ := fun _ : Fin D => ℚ) e0
  let g : LinearMap.ker f →ₗ[ℚ] ℚ :=
    proj0.comp (V.subtype.comp (LinearMap.ker f).subtype)
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i.val = 0
    · have hi' : i = e0 := Fin.ext hi
      rw [hi']
      exact hxy
    · let j : Fin D := ⟨i.val - 1, by omega⟩
      have hji : j.val + 1 = i.val := by dsimp [j]; omega
      have hlt : j.val + 1 < D := by rw [hji]; exact i.isLt
      have hidx : (⟨j.val + 1, hlt⟩ : Fin D) = i := Fin.ext hji
      have hx : shiftOne D (x.val : Fin D → ℚ) = 0 := by
        have hxV : f x.val = 0 := LinearMap.mem_ker.mp x.property
        change f x.val = 0
        exact hxV
      have hy : shiftOne D (y.val : Fin D → ℚ) = 0 := by
        have hyV : f y.val = 0 := LinearMap.mem_ker.mp y.property
        change f y.val = 0
        exact hyV
      have hx' := congrFun hx j
      have hy' := congrFun hy j
      have hxi : x.val.val i = 0 := by
        rw [← hidx]
        simpa [shiftOne_apply, hlt] using hx'
      have hyi : y.val.val i = 0 := by
        rw [← hidx]
        simpa [shiftOne_apply, hlt] using hy'
      exact hxi.trans hyi.symm
  have hker : Module.finrank ℚ (LinearMap.ker f) ≤ 1 := by
    calc
      Module.finrank ℚ (LinearMap.ker f) =
          Module.finrank ℚ (LinearMap.range g) := by
            symm
            exact LinearMap.finrank_range_of_inj hg
      _ ≤ Module.finrank ℚ ℚ := Submodule.finrank_le _
      _ = 1 := by simp
  have hnull := f.finrank_range_add_finrank_ker
  have hrange : LinearMap.range f = V.map (shiftOne D) := by
    ext z
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.1, x.2, hx⟩
    · rintro ⟨x, hx, hzx⟩
      exact ⟨⟨x, hx⟩, hzx⟩
  have hle : V.map (shiftOne D) ≤ shiftedCarrySpace V := by
    dsimp [shiftedCarrySpace]
    exact le_sup_left
  have hrank : Module.finrank ℚ (LinearMap.range f) ≤
      Module.finrank ℚ (shiftedCarrySpace V) := by
    rw [hrange]
    exact Submodule.finrank_mono hle
  omega

/-- If the carry space is generated by a set of realized collision vectors,
its digit-rank space is generated by applying the two source digit forms to
those same generators. This is the span-level bridge needed to choose a basis
from the finite family of shifted collision vectors. -/
theorem shiftedCarrySpace_span (D : ℕ) (S : Set (Fin D → ℚ)) :
    shiftedCarrySpace (Submodule.span ℚ S) =
      Submodule.span ℚ ((shiftOne D '' S) ∪ (shiftTwo D '' S)) := by
  rw [shiftedCarrySpace, Submodule.map_span, Submodule.map_span,
    ← Submodule.span_union]

/-- The shifted collision forms contain a basis for their generated digit-rank
space. In particular, every basis vector is literally one of the two shifted
collision generators, as in the fixed-rule basis choice of the digit-rank
counting argument. -/
theorem exists_shifted_collision_basis (D : ℕ)
    (S : Set (Fin D → ℚ)) :
    ∃ T : Set (Fin D → ℚ),
      T ⊆ (shiftOne D '' S) ∪ (shiftTwo D '' S) ∧
      Submodule.span ℚ T = shiftedCarrySpace (Submodule.span ℚ S) ∧
      LinearIndependent ℚ ((↑) : T → (Fin D → ℚ)) := by
  obtain ⟨T, hsub, hspan, hli⟩ :=
    exists_linearIndependent ℚ ((shiftOne D '' S) ∪ (shiftTwo D '' S) : Set (Fin D → ℚ))
  refine ⟨T, hsub, ?_, hli⟩
  rw [shiftedCarrySpace_span]
  exact hspan

/-- If the collision generators lie in the finite-dimensional digit space,
there is a finite digit-rank basis selected from their two shifted copies.
Its cardinality is exactly the digit rank, not merely bounded by it. -/
theorem exists_shifted_collision_finset_basis (D : ℕ)
    (S : Set (Fin D → ℚ)) :
    ∃ T : Finset (Fin D → ℚ),
      (↑T : Set (Fin D → ℚ)) ⊆ (shiftOne D '' S) ∪ (shiftTwo D '' S) ∧
      T.card = Module.finrank ℚ
        (shiftedCarrySpace (Submodule.span ℚ S)) ∧
      Submodule.span ℚ (T : Set (Fin D → ℚ)) =
        shiftedCarrySpace (Submodule.span ℚ S) ∧
      LinearIndepOn ℚ id (T : Set (Fin D → ℚ)) := by
  let G : Set (Fin D → ℚ) := (shiftOne D '' S) ∪ (shiftTwo D '' S)
  obtain ⟨T, hTG, hcard, hspan, hli⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℚ G
  refine ⟨T, ?_, ?_, ?_, hli⟩
  · simpa [G] using hTG
  · change T.card = Module.finrank ℚ
      (Submodule.span ℚ ((shiftOne D '' S) ∪ (shiftTwo D '' S))) at hcard
    rw [shiftedCarrySpace_span]
    exact hcard
  · change Submodule.span ℚ (T : Set (Fin D → ℚ)) =
      Submodule.span ℚ ((shiftOne D '' S) ∪ (shiftTwo D '' S)) at hspan
    rw [shiftedCarrySpace_span]
    exact hspan

/-- The digit rank attached to a rational repeated-key carry subspace. -/
noncomputable def digitRank {D : ℕ} (V : Submodule ℚ (Fin D → ℚ)) : ℕ :=
  Module.finrank ℚ (shiftedCarrySpace V)

/-- Select a basis of the shifted span of bounded integer collision vectors.
Every selected basis vector retains an integer representative with the same
coordinate bound; this is the concrete bridge from carry differences to the
projection-code estimate. -/
theorem exists_bounded_shifted_collision_basis {D n h : ℕ}
    (delta : Fin n → Fin D → ℤ)
    (hdelta : ∀ a i, |delta a i| ≤ (h : ℤ)) :
    ∃ T : Finset (Fin D → ℚ),
      T.card = digitRank (Submodule.span ℚ
        (Set.range fun a : Fin n => fun i : Fin D => (delta a i : ℚ))) ∧
      Submodule.span ℚ (T : Set (Fin D → ℚ)) = shiftedCarrySpace
        (Submodule.span ℚ (Set.range fun a : Fin n =>
          fun i : Fin D => (delta a i : ℚ))) ∧
      ∀ u ∈ T, ∃ z : Fin D → ℤ,
        (∀ i, (z i : ℚ) = u i) ∧ ∀ i, |z i| ≤ (h : ℤ) := by
  let S : Set (Fin D → ℚ) := Set.range fun a : Fin n =>
    fun i : Fin D => (delta a i : ℚ)
  obtain ⟨T, hsub, hcard, hspan, _⟩ := exists_shifted_collision_finset_basis D S
  refine ⟨T, ?_, ?_, ?_⟩
  · simpa [digitRank, S] using hcard
  · simpa [S] using hspan
  · intro u hu
    have humem : u ∈ (T : Set (Fin D → ℚ)) := hu
    have hmem := hsub humem
    rcases hmem with hmem | hmem
    · rcases hmem with ⟨x, hx, hxu⟩
      rcases hx with ⟨a, hax⟩
      subst x
      refine ⟨shiftOneInt D (delta a), ?_, ?_⟩
      · intro i
        have hcoord := congrFun hxu i
        rw [shiftOne_cast_int] at hcoord
        exact hcoord
      · intro i
        exact shiftOneInt_abs_le (delta a) (hdelta a) i
    · rcases hmem with ⟨x, hx, hxu⟩
      rcases hx with ⟨a, hax⟩
      subst x
      refine ⟨shiftTwoInt D (delta a), ?_, ?_⟩
      · intro i
        have hcoord := congrFun hxu i
        rw [shiftTwo_cast_int] at hcoord
        exact hcoord
      · intro i
        exact shiftTwoInt_abs_le (delta a) (hdelta a) i

/-- Select a basis of the rational span of a bounded finite family of
integer vectors from that family itself. Thus every basis vector inherits the
same coordinate bound, for the carry-correction channel whose rank can be
smaller than the shifted digit rank. -/
theorem exists_bounded_integer_span_basis {D n h : ℕ}
    (delta : Fin n → Fin D → ℤ)
    (hdelta : ∀ a i, |delta a i| ≤ (h : ℤ)) :
    ∃ T : Finset (Fin D → ℚ),
      T.card = Module.finrank ℚ (Submodule.span ℚ
        (Set.range fun a : Fin n => fun i : Fin D => (delta a i : ℚ))) ∧
      Submodule.span ℚ (T : Set (Fin D → ℚ)) = Submodule.span ℚ
        (Set.range fun a : Fin n => fun i : Fin D => (delta a i : ℚ)) ∧
      ∀ u ∈ T, ∃ z : Fin D → ℤ,
        (∀ i, (z i : ℚ) = u i) ∧ ∀ i, |z i| ≤ (h : ℤ) := by
  let S : Set (Fin D → ℚ) := Set.range fun a : Fin n =>
    fun i : Fin D => (delta a i : ℚ)
  obtain ⟨T, hsub, hcard, hspan, _hli⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℚ S
  refine ⟨T, ?_, ?_, ?_⟩
  · simpa [S] using hcard
  · simpa [S] using hspan
  · intro u hu
    have hmem : u ∈ S := hsub hu
    rcases hmem with ⟨a, ha⟩
    refine ⟨delta a, ?_, hdelta a⟩
    exact congrFun ha

/-- The joint range of two independent finite code channels is bounded by
product of their individual range sizes. This is the counting step for
combining start-digit and carry-correction codes. -/
theorem joint_range_ncard_le_mul {α β γ δ : Type*}
    [Finite α] [Finite β]
    (f : α → γ) (g : β → δ) :
    Set.ncard (Set.range fun p : α × β => (f p.1, g p.2)) ≤
      Set.ncard (Set.range f) * Set.ncard (Set.range g) := by
  have htarget : (Set.range f ×ˢ Set.range g).Finite :=
    (Set.finite_range f).prod (Set.finite_range g)
  calc
    _ ≤ (Set.range f ×ˢ Set.range g).ncard := by
      apply Set.ncard_le_ncard_of_injOn (fun z => z)
      · rintro ⟨u, v⟩ ⟨⟨a, b⟩, h⟩
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      · intro z hz z' hz' heq
        exact heq
    _ = _ := Set.ncard_prod

/-- Equality of dot products on a generating family extends to its rational
span. This lets a finite digit-rank basis code determine the projections of
every shifted carry vector, even when the digit word itself is outside that
span. -/
theorem dotProduct_eq_on_span {D : ℕ} (S : Set (Fin D → ℚ))
    (x y : Fin D → ℚ)
    (hxy : ∀ v ∈ S, (∑ i, v i * x i) = ∑ i, v i * y i) :
    ∀ v ∈ Submodule.span ℚ S, (∑ i, v i * x i) = ∑ i, v i * y i := by
  let f : (Fin D → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v => ∑ i, v i * (x i - y i)
      map_add' := by
        intro v w
        change (∑ i, (v i + w i) * (x i - y i)) = _
        calc
          _ = ∑ i, (v i * (x i - y i) + w i * (x i - y i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = _ := Finset.sum_add_distrib
      map_smul' := by
        intro c v
        change (∑ i, (c * v i) * (x i - y i)) = c * ∑ i, v i * (x i - y i)
        calc
          _ = ∑ i, c * (v i * (x i - y i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = _ := by
            symm
            exact Finset.mul_sum .. }
  have hS : S ≤ LinearMap.ker f := by
    intro v hv
    change (∑ i, v i * (x i - y i)) = 0
    have heq : (∑ i, v i * (x i - y i)) =
        (∑ i, v i * x i) - ∑ i, v i * y i := by
      calc
        _ = ∑ i, (v i * x i - v i * y i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by rw [← Finset.sum_sub_distrib]
    rw [heq]
    exact sub_eq_zero.mpr (hxy v hv)
  have hspan : Submodule.span ℚ S ≤ LinearMap.ker f :=
    Submodule.span_le.mpr hS
  intro v hv
  have hvker : f v = 0 := LinearMap.mem_ker.mp (hspan hv)
  change (∑ i, v i * (x i - y i)) = 0 at hvker
  have heq : (∑ i, v i * (x i - y i)) =
      (∑ i, v i * x i) - ∑ i, v i * y i := by
    calc
      _ = ∑ i, (v i * x i - v i * y i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [← Finset.sum_sub_distrib]
  rw [heq] at hvker
  exact sub_eq_zero.mp hvker

/-- Dot products against a spanning family determine a vector within its
span. This is the injectivity ingredient for encoding carry differences by
projections onto a digit-rank basis. -/
theorem innerProducts_determine_span {D : ℕ} (S : Set (Fin D → ℚ))
    {x y : Fin D → ℚ}
    (hx : x ∈ Submodule.span ℚ S) (hy : y ∈ Submodule.span ℚ S)
    (hproj : ∀ v ∈ S, (∑ i, v i * x i) = ∑ i, v i * y i) : x = y := by
  let d : Fin D → ℚ := x - y
  have hdspan : d ∈ Submodule.span ℚ S := Submodule.sub_mem _ hx hy
  have horth : ∀ z ∈ Submodule.span ℚ S, (∑ i, z i * d i) = 0 := by
    intro z hz
    have heq := dotProduct_eq_on_span S x y hproj z hz
    have hsub : (∑ i, z i * (x i - y i)) =
        (∑ i, z i * x i) - ∑ i, z i * y i := by
      calc
        _ = ∑ i, (z i * x i - z i * y i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by rw [← Finset.sum_sub_distrib]
    change (∑ i, z i * (x i - y i)) = 0
    rw [hsub, heq]
    ring
  have hsq : (∑ i, d i * d i) = 0 := horth d hdspan
  have hzero : ∀ i, d i = 0 := by
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => mul_self_nonneg (d j))).mp hsq i (Finset.mem_univ i)
    exact (mul_self_eq_zero.mp hi)
  have hxy : x - y = 0 := by
    funext i
    simpa [d] using hzero i
  exact sub_eq_zero.mp hxy

/-- Even without a geometric condition, carry dimension exceeds digit rank
by at most one. -/
theorem finrank_le_digitRank_add_one {D : ℕ} (hD : 0 < D)
    (V : Submodule ℚ (Fin D → ℚ)) :
    Module.finrank ℚ V ≤ digitRank V + 1 := by
  simpa [digitRank] using finrank_le_shiftedCarrySpace_add_one hD V

set_option linter.style.haveILetI false
/-- The number of integer-valued projection codes of length `m`, when every
entry is in `[-B,B]`, is at most `(2B+1)^m`. This is the finite counting step
used after selecting a digit-rank basis. -/
theorem boundedIntegerCode_card (m B : ℕ) :
    Nat.card {f : Fin m → ℤ // ∀ i, -(B : ℤ) ≤ f i ∧ f i ≤ B} ≤
      (2 * B + 1) ^ m := by
  classical
  let I : Set ℤ := Set.Icc (-(B : ℤ)) (B : ℤ)
  have hIfinite : I.Finite := Set.finite_Icc _ _
  haveI : Fintype I := hIfinite.fintype
  let C := {f : Fin m → ℤ // ∀ i, -(B : ℤ) ≤ f i ∧ f i ≤ B}
  let encode : C → (Fin m → I) := fun f i => ⟨f.1 i, f.2 i⟩
  have hencode : Function.Injective encode := by
    intro f g h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  haveI : Finite C := Finite.of_injective encode hencode
  haveI : Fintype C := Fintype.ofFinite C
  have hcardI : Fintype.card I = 2 * B + 1 := by
    rw [Set.fintypeCard_eq_ncard, Set.ncard_eq_toFinset_card I hIfinite]
    norm_num [I, Int.card_Icc]
    omega
  calc
    Nat.card C = Fintype.card C := by rw [Nat.card_eq_fintype_card]
    _ ≤ Fintype.card (Fin m → I) := Fintype.card_le_of_injective encode hencode
    _ = Fintype.card I ^ m := by simp
    _ = (2 * B + 1) ^ m := by rw [hcardI]

set_option linter.style.haveILetI false
/-- Set-cardinality version of `boundedIntegerCode_card`, suitable for
bounding the range of a projection-code map. -/
theorem boundedIntegerCode_ncard (m B : ℕ) :
    Set.ncard {f : Fin m → ℤ | ∀ i, -(B : ℤ) ≤ f i ∧ f i ≤ B} ≤
      (2 * B + 1) ^ m := by
  classical
  let I : Set ℤ := Set.Icc (-(B : ℤ)) (B : ℤ)
  have hIfinite : I.Finite := Set.finite_Icc _ _
  haveI : Fintype I := hIfinite.fintype
  let C : Set (Fin m → ℤ) := {f | ∀ i, -(B : ℤ) ≤ f i ∧ f i ≤ B}
  let encode : Set.Elem C → (Fin m → I) := fun f i => ⟨f.1 i, f.2 i⟩
  have hencode : Function.Injective encode := by
    intro f g h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  have hcardI : Fintype.card I = 2 * B + 1 := by
    rw [Set.fintypeCard_eq_ncard, Set.ncard_eq_toFinset_card I hIfinite]
    norm_num [I, Int.card_Icc]
    omega
  calc
    Set.ncard C = Set.ncard (Set.univ : Set (Set.Elem C)) := by
      rw [Set.ncard_coe]
    _ ≤ Set.ncard (Set.univ : Set (Fin m → I)) := by
      apply Set.ncard_le_ncard_of_injOn encode
      · intro f hf
        simp
      · intro f hf g hg h
        exact hencode h
    _ = Fintype.card (Fin m → I) := by simp
    _ = Fintype.card I ^ m := by simp
    _ = (2 * B + 1) ^ m := by rw [hcardI]

/-- An injective integer-coordinate encoding turns a bounded range into the
standard bounded-code cardinality estimate. -/
theorem ncard_le_boundedIntegerCode_of_injOn (m B : ℕ) {α : Type*}
    (A : Set α) (encode : α → Fin m → ℤ)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, encode x = encode y → x = y)
    (hbound : ∀ x ∈ A, ∀ i, -(B : ℤ) ≤ encode x i ∧ encode x i ≤ B) :
    Set.ncard A ≤ (2 * B + 1) ^ m := by
  classical
  let I : Set ℤ := Set.Icc (-(B : ℤ)) (B : ℤ)
  have hIfinite : I.Finite := Set.finite_Icc _ _
  haveI : Fintype I := hIfinite.fintype
  let C : Set (Fin m → ℤ) := {f | ∀ i, -(B : ℤ) ≤ f i ∧ f i ≤ B}
  let encodeC : Set.Elem C → (Fin m → I) := fun f i => ⟨f.1 i, f.2 i⟩
  have hencodeC : Function.Injective encodeC := by
    intro f g h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  haveI : Finite (Set.Elem C) := Finite.of_injective encodeC hencodeC
  have hle : Set.ncard A ≤ Set.ncard C := by
    apply Set.ncard_le_ncard_of_injOn encode
    · intro x hx
      exact hbound x hx
    · intro x hx y hy hxy
      exact hinj x hx y hy hxy
  exact hle.trans (boundedIntegerCode_ncard m B)

/-- Joint bounded integer-vector channels have the product of their separate
box-code bounds. This is useful when two parts of a certificate are controlled
by different finite input spaces. -/
theorem joint_bounded_integer_range_ncard_le
    {α β : Type*} {m n A B : ℕ} [Finite α] [Finite β]
    (f : α → Fin m → ℤ) (g : β → Fin n → ℤ)
    (hf : ∀ a i, -(A : ℤ) ≤ f a i ∧ f a i ≤ A)
    (hg : ∀ b i, -(B : ℤ) ≤ g b i ∧ g b i ≤ B) :
    Set.ncard (Set.range fun p : α × β => (f p.1, g p.2)) ≤
      (2 * A + 1) ^ m * (2 * B + 1) ^ n := by
  have hF : Set.ncard (Set.range f) ≤ (2 * A + 1) ^ m := by
    apply ncard_le_boundedIntegerCode_of_injOn m A (Set.range f) id
    · intro x hx y hy heq
      exact heq
    · rintro _ ⟨a, rfl⟩ i
      exact hf a i
  have hG : Set.ncard (Set.range g) ≤ (2 * B + 1) ^ n := by
    apply ncard_le_boundedIntegerCode_of_injOn n B (Set.range g) id
    · intro x hx y hy heq
      exact heq
    · rintro _ ⟨b, rfl⟩ i
      exact hg b i
  calc
    _ ≤ Set.ncard (Set.range f) * Set.ncard (Set.range g) :=
      joint_range_ncard_le_mul f g
    _ ≤ (2 * A + 1) ^ m * (2 * B + 1) ^ n := Nat.mul_le_mul hF hG

/-- Recovering a bounded integer vector from its initial coordinate and its
first shift costs at most one extra coordinate's worth of possibilities. -/
theorem ncard_range_le_endpoint_mul_shift_range {D h n : ℕ} (hD : 0 < D)
    (delta : Fin n → Fin D → ℤ)
    (hdelta : ∀ a i, |delta a i| ≤ (h : ℤ)) :
    Set.ncard (Set.range delta) ≤ (2 * h + 1) *
      Set.ncard (Set.range fun a => shiftOneInt D (delta a)) := by
  classical
  let e0 : Fin D := ⟨0, hD⟩
  let Z : Set ℤ := Set.range fun a => delta a e0
  let B : Set (Fin D → ℤ) := Set.range fun a => shiftOneInt D (delta a)
  let A : Set (Fin D → ℤ) := Set.range delta
  let code : (Fin D → ℤ) → ℤ × (Fin D → ℤ) := fun x => (x e0, shiftOneInt D x)
  have hZ : Z.ncard ≤ 2 * h + 1 := by
    have hZ' := ncard_le_boundedIntegerCode_of_injOn 1 h Z (fun z _ => z)
      (by
        intro x hx y hy hxy
        exact congrFun hxy ⟨0, by omega⟩)
      (by
        intro x hx i
        rcases hx with ⟨a, rfl⟩
        exact abs_le.mp (hdelta a e0))
    simpa using hZ'
  have hcode : A.ncard ≤ (Z ×ˢ B).ncard := by
    apply Set.ncard_le_ncard_of_injOn code
    · intro x hx
      rcases hx with ⟨a, rfl⟩
      exact ⟨⟨a, rfl⟩, ⟨a, rfl⟩⟩
    · intro x hx y hy hxy
      apply eq_of_firstCoord_eq_shiftOneInt_eq hD (congrArg Prod.fst hxy)
        (congrArg Prod.snd hxy)
  calc
    A.ncard ≤ Z.ncard * B.ncard := by simpa [Set.ncard_prod] using hcode
    _ ≤ (2 * h + 1) * B.ncard := Nat.mul_le_mul_right _ hZ
set_option linter.style.haveILetI true

/-- A bounded integer coefficient vector paired with bounded integer digits
has a dot product of size at most the ambient dimension times the product of
the coordinate bounds. This is the elementary code-range estimate for the
rank-sensitive digit certificate. -/
theorem integer_dot_product_abs_le {D h q : ℕ} (u y : Fin D → ℤ)
    (hu : ∀ i, |u i| ≤ (h : ℤ)) (hy : ∀ i, |y i| ≤ (q : ℤ)) :
    |∑ i, u i * y i| ≤ (D : ℤ) * h * q := by
  have hsum := Finset.abs_sum_le_sum_abs
    (s := Finset.univ) (f := fun i : Fin D => u i * y i)
  calc
    |∑ i, u i * y i| ≤ ∑ i ∈ Finset.univ, |u i * y i| := by
      simpa using hsum
    _ ≤ ∑ i ∈ Finset.univ, (h : ℤ) * q := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      have hu0 : 0 ≤ |u i| := abs_nonneg _
      have hy0 : 0 ≤ |y i| := abs_nonneg _
      have hh0 : 0 ≤ (h : ℤ) := by positivity
      have hq0 : 0 ≤ (q : ℤ) := by positivity
      nlinarith [hu i, hy i]
    _ = (D : ℤ) * h * q := by simp [mul_assoc]

/-- Jointly count digit and carry projections when the two channels use
*different* bounded coefficient families and possibly different ranks. This
is the product code needed when start digits are encoded in the shifted carry
space, while carry corrections are encoded in the original carry span. -/
theorem joint_two_basis_digit_carry_projection_code_ncard_le
    {D h₁ h₂ q₁ q₂ m₁ m₂ : ℕ} {α β : Type*} [Finite α] [Finite β]
    (forms₁ : Fin m₁ → Fin D → ℤ)
    (hforms₁ : ∀ r i, |forms₁ r i| ≤ (h₁ : ℤ))
    (digits : α → Fin D → ℤ)
    (hdigits : ∀ a i, |digits a i| ≤ (q₁ : ℤ))
    (forms₂ : Fin m₂ → Fin D → ℤ)
    (hforms₂ : ∀ r i, |forms₂ r i| ≤ (h₂ : ℤ))
    (delta : β → Fin D → ℤ)
    (hdelta : ∀ a i, |delta a i| ≤ (q₂ : ℤ)) :
    Set.ncard (Set.range fun p : α × β =>
      ((fun r => ∑ i, forms₁ r i * digits p.1 i),
       fun r => ∑ i, forms₂ r i * delta p.2 i)) ≤
      (2 * D * h₁ * q₁ + 1) ^ m₁ * (2 * D * h₂ * q₂ + 1) ^ m₂ := by
  have hdigits' : ∀ a r,
      -(D * h₁ * q₁ : ℕ) ≤ (∑ i, forms₁ r i * digits a i) ∧
      (∑ i, forms₁ r i * digits a i) ≤ (D * h₁ * q₁ : ℕ) := by
    intro a r
    have hd := integer_dot_product_abs_le (forms₁ r) (digits a)
      (fun i => hforms₁ r i) (hdigits a)
    have hc : ((D * h₁ * q₁ : ℕ) : ℤ) = (D : ℤ) * h₁ * q₁ := by push_cast; ring
    have hd' : |∑ i, forms₁ r i * digits a i| ≤ ((D * h₁ * q₁ : ℕ) : ℤ) := by
      rw [hc]
      exact hd
    exact abs_le.mp hd'
  have hdelta' : ∀ a r,
      -(D * h₂ * q₂ : ℕ) ≤ (∑ i, forms₂ r i * delta a i) ∧
      (∑ i, forms₂ r i * delta a i) ≤ (D * h₂ * q₂ : ℕ) := by
    intro a r
    have hd := integer_dot_product_abs_le (forms₂ r) (delta a)
      (fun i => hforms₂ r i) (hdelta a)
    have hc : ((D * h₂ * q₂ : ℕ) : ℤ) = (D : ℤ) * h₂ * q₂ := by push_cast; ring
    have hd' : |∑ i, forms₂ r i * delta a i| ≤ ((D * h₂ * q₂ : ℕ) : ℤ) := by
      rw [hc]
      exact hd
    exact abs_le.mp hd'
  have hmain := joint_bounded_integer_range_ncard_le
    (fun a r => ∑ i, forms₁ r i * digits a i)
    (fun a r => ∑ i, forms₂ r i * delta a i) hdigits' hdelta'
  calc
    _ ≤ (2 * (D * h₁ * q₁) + 1) ^ m₁ * (2 * (D * h₂ * q₂) + 1) ^ m₂ := hmain
    _ = _ := by congr 1 <;> ring

/-- Jointly counting start-digit projections and carry-vector projections
pays the product of the two rank-sized box bounds, using the same bounded
coefficient family in each channel. -/
theorem joint_digit_carry_projection_code_ncard_le
    {D h q₁ q₂ m : ℕ} {α β : Type*} [Finite α] [Finite β]
    (forms : Fin m → Fin D → ℤ)
    (hforms : ∀ r i, |forms r i| ≤ (h : ℤ))
    (digits : α → Fin D → ℤ)
    (hdigits : ∀ a i, |digits a i| ≤ (q₁ : ℤ))
    (delta : β → Fin D → ℤ)
    (hdelta : ∀ a i, |delta a i| ≤ (q₂ : ℤ)) :
    Set.ncard (Set.range fun p : α × β =>
      ((fun r => ∑ i, forms r i * digits p.1 i),
       fun r => ∑ i, forms r i * delta p.2 i)) ≤
      (2 * D * h * q₁ + 1) ^ m * (2 * D * h * q₂ + 1) ^ m := by
  have hdigits' : ∀ a r,
      -(D * h * q₁ : ℕ) ≤ (∑ i, forms r i * digits a i) ∧
      (∑ i, forms r i * digits a i) ≤ (D * h * q₁ : ℕ) := by
    intro a r
    have hd := integer_dot_product_abs_le (forms r) (digits a)
      (fun i => hforms r i) (hdigits a)
    have hc : ((D * h * q₁ : ℕ) : ℤ) = (D : ℤ) * h * q₁ := by push_cast; ring
    have hd' : |∑ i, forms r i * digits a i| ≤ ((D * h * q₁ : ℕ) : ℤ) := by
      rw [hc]
      exact hd
    exact abs_le.mp hd'
  have hdelta' : ∀ a r,
      -(D * h * q₂ : ℕ) ≤ (∑ i, forms r i * delta a i) ∧
      (∑ i, forms r i * delta a i) ≤ (D * h * q₂ : ℕ) := by
    intro a r
    have hd := integer_dot_product_abs_le (forms r) (delta a)
      (fun i => hforms r i) (hdelta a)
    have hc : ((D * h * q₂ : ℕ) : ℤ) = (D : ℤ) * h * q₂ := by push_cast; ring
    have hd' : |∑ i, forms r i * delta a i| ≤ ((D * h * q₂ : ℕ) : ℤ) := by
      rw [hc]
      exact hd
    exact abs_le.mp hd'
  have hmain := joint_bounded_integer_range_ncard_le
    (fun a r => ∑ i, forms r i * digits a i)
    (fun a r => ∑ i, forms r i * delta a i) hdigits' hdelta'
  calc
    _ ≤ (2 * (D * h * q₁) + 1) ^ m * (2 * (D * h * q₂) + 1) ^ m := hmain
    _ = _ := by congr 1 <;> ring

/-- The number of vectors of `m` digit-form values on bounded integer digits
is at most `(2 D h q + 1)^m` when every coefficient vector has coordinate
bound `h` and every digit has coordinate bound `q`. This is the finite code
count for the selected digit-rank basis. -/
theorem digit_projection_code_ncard_le {D h q m : ℕ}
    (forms : Fin m → Fin D → ℤ)
    (hforms : ∀ r i, |forms r i| ≤ (h : ℤ)) :
    Set.ncard (Set.range (fun y : {y : Fin D → ℤ // ∀ i, |y i| ≤ (q : ℤ)} =>
      fun r => ∑ i, forms r i * y.1 i)) ≤ (2 * D * h * q + 1) ^ m := by
  let A : Set (Fin m → ℤ) := Set.range (fun y :
    {y : Fin D → ℤ // ∀ i, |y i| ≤ (q : ℤ)} =>
      fun r => ∑ i, forms r i * y.1 i)
  have hmain : A.ncard ≤ (2 * (D * h * q) + 1) ^ m := by
    apply ncard_le_boundedIntegerCode_of_injOn m (D * h * q) A id
    · intro x hx y hy hxy
      exact hxy
    · intro x hx r
      rcases hx with ⟨y, rfl⟩
      have hbound := integer_dot_product_abs_le (forms r) y.1
        (fun i => hforms r i) y.2
      have hcast : ((D * h * q : ℕ) : ℤ) = (D : ℤ) * h * q := by
        push_cast
        ring
      have hbound' : |∑ i, forms r i * y.1 i| ≤ ((D * h * q : ℕ) : ℤ) := by
        rw [hcast]
        exact hbound
      rw [abs_le] at hbound'
      simpa [A] using hbound'
  change A.ncard ≤ (2 * D * h * q + 1) ^ m
  calc
    A.ncard ≤ (2 * (D * h * q) + 1) ^ m := hmain
    _ = (2 * D * h * q + 1) ^ m := by congr 1; ring

/-- For any finite family of bounded integer vectors, the joint values of
`m` bounded coefficient forms lie in a box with side length `2 D h q + 1`.
Unlike the separating-code lemmas below, this counts projection outcomes and
does not require the forms to recover their input vector. -/
theorem bounded_integer_projection_outcomes_ncard_le {D h q m n : ℕ}
    (forms : Fin m → Fin D → ℤ)
    (hforms : ∀ r i, |forms r i| ≤ (h : ℤ))
    (delta : Fin n → Fin D → ℤ)
    (hdelta : ∀ a i, |delta a i| ≤ (q : ℤ)) :
    Set.ncard (Set.range (fun a r => ∑ i, forms r i * delta a i)) ≤
      (2 * D * h * q + 1) ^ m := by
  let A : Set (Fin m → ℤ) := Set.range (fun a r => ∑ i, forms r i * delta a i)
  have hbound : ∀ x ∈ A, ∀ r,
      -(D * h * q : ℕ) ≤ x r ∧ x r ≤ (D * h * q : ℕ) := by
    intro x hx r
    rcases hx with ⟨a, rfl⟩
    have hdot := integer_dot_product_abs_le (forms r) (delta a)
      (fun i => hforms r i) (hdelta a)
    have hcast : ((D * h * q : ℕ) : ℤ) = (D : ℤ) * h * q := by
      push_cast
      ring
    rw [abs_le] at hdot
    change -((D * h * q : ℕ) : ℤ) ≤
        (∑ i, forms r i * delta a i) ∧
      (∑ i, forms r i * delta a i) ≤ ((D * h * q : ℕ) : ℤ)
    rw [hcast]
    exact hdot
  have hmain := ncard_le_boundedIntegerCode_of_injOn m (D * h * q)
    A id (by intro x hx y hy heq; exact heq) hbound
  change A.ncard ≤ (2 * D * h * q + 1) ^ m
  calc
    A.ncard ≤ (2 * (D * h * q) + 1) ^ m := hmain
    _ = (2 * D * h * q + 1) ^ m := by congr 1; ring

/-- If bounded coefficient forms separate a family of bounded integer
vectors, their range is counted by the corresponding bounded projection
codes. The injectivity hypothesis is what connects the abstract range bound
to actual carry-difference vectors. -/
theorem bounded_separating_projection_code_ncard_le {D h q m n : ℕ}
    (forms : Fin m → Fin D → ℤ)
    (hforms : ∀ r i, |forms r i| ≤ (h : ℤ))
    (delta : Fin n → Fin D → ℤ)
    (hdelta : ∀ a i, |delta a i| ≤ (q : ℤ))
    (hsep : ∀ a b, (∀ r, (∑ i, forms r i * delta a i) =
      ∑ i, forms r i * delta b i) → delta a = delta b) :
    Set.ncard (Set.range delta) ≤ (2 * D * h * q + 1) ^ m := by
  let encode : (Fin D → ℤ) → Fin m → ℤ := fun y r =>
    ∑ i, forms r i * y i
  have hinj : ∀ x ∈ Set.range delta, ∀ y ∈ Set.range delta,
      encode x = encode y → x = y := by
    intro x hx y hy heq
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    apply hsep a b
    intro r
    exact congrFun heq r
  have hbound : ∀ x ∈ Set.range delta, ∀ r,
      -(D * h * q : ℕ) ≤ encode x r ∧ encode x r ≤ (D * h * q : ℕ) := by
    intro x hx r
    rcases hx with ⟨a, rfl⟩
    have hd := integer_dot_product_abs_le (forms r) (delta a)
      (fun i => hforms r i) (hdelta a)
    have hcast : ((D * h * q : ℕ) : ℤ) = (D : ℤ) * h * q := by
      push_cast
      ring
    rw [abs_le] at hd
    change -((D * h * q : ℕ) : ℤ) ≤ ∑ i, forms r i * delta a i ∧
      (∑ i, forms r i * delta a i) ≤ ((D * h * q : ℕ) : ℤ)
    rw [hcast]
    exact hd
  have hmain := ncard_le_boundedIntegerCode_of_injOn m (D * h * q)
    (Set.range delta) encode hinj hbound
  calc
    Set.ncard (Set.range delta) ≤ (2 * (D * h * q) + 1) ^ m := hmain
    _ = (2 * D * h * q + 1) ^ m := by congr 1; ring

/-- A spanning family of bounded integer forms separates all bounded integer
vectors in its rational span, so the projection code counts their range. -/
theorem bounded_span_projection_code_ncard_le {D h q m n : ℕ}
    (S : Set (Fin D → ℚ))
    (forms : Fin m → Fin D → ℤ)
    (hforms : ∀ r i, |forms r i| ≤ (h : ℤ))
    (hforms_span : ∀ v ∈ S, ∃ r, (fun i => (forms r i : ℚ)) = v)
    (delta : Fin n → Fin D → ℤ)
    (hdelta : ∀ a i, |delta a i| ≤ (q : ℤ))
    (hdelta_span : ∀ a, (fun i => (delta a i : ℚ)) ∈ Submodule.span ℚ S) :
    Set.ncard (Set.range delta) ≤ (2 * D * h * q + 1) ^ m := by
  have hsep : ∀ a b, (∀ r, (∑ i, forms r i * delta a i) =
      ∑ i, forms r i * delta b i) → delta a = delta b := by
    intro a b hproj
    have hproj' : ∀ v ∈ S,
        (∑ i, v i * (delta a i : ℚ)) = ∑ i, v i * (delta b i : ℚ) := by
      intro v hv
      obtain ⟨r, rfl⟩ := hforms_span v hv
      have hc : (∑ i, (forms r i : ℚ) * (delta a i : ℚ)) =
          ∑ i, (forms r i : ℚ) * (delta b i : ℚ) := by
        exact_mod_cast hproj r
      exact hc
    have heq := innerProducts_determine_span S (hdelta_span a) (hdelta_span b) hproj'
    funext i
    exact Int.cast_injective (congrFun heq i)
  exact bounded_separating_projection_code_ncard_le forms hforms delta hdelta hsep

/-- The separating projection estimate for any finite indexing type of
forms, with the number of forms expressed by its cardinality. -/
theorem bounded_separating_projection_code_ncard_le_of_fintype
    {D h q : ℕ} {ι : Type*} [Fintype ι]
    (forms : ι → Fin D → ℤ)
    (hforms : ∀ r i, |forms r i| ≤ (h : ℤ))
    {n : ℕ} (delta : Fin n → Fin D → ℤ)
    (hdelta : ∀ a i, |delta a i| ≤ (q : ℤ))
    (hsep : ∀ a b, (∀ r, (∑ i, forms r i * delta a i) =
      ∑ i, forms r i * delta b i) → delta a = delta b) :
    Set.ncard (Set.range delta) ≤ (2 * D * h * q + 1) ^ Fintype.card ι := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let forms' : Fin (Fintype.card ι) → Fin D → ℤ := fun r => forms (e.symm r)
  have hforms' : ∀ r i, |forms' r i| ≤ (h : ℤ) := by
    intro r i
    exact hforms (e.symm r) i
  have hsep' : ∀ a b, (∀ r, (∑ i, forms' r i * delta a i) =
      ∑ i, forms' r i * delta b i) → delta a = delta b := by
    intro a b h
    apply hsep a b
    intro r
    simpa [forms'] using h (e r)
  simpa [forms'] using
    bounded_separating_projection_code_ncard_le forms' hforms' delta hdelta hsep'

/-- The span-based projection count for an arbitrary finite indexed family
of bounded integer lifts. -/
theorem bounded_span_projection_code_ncard_le_of_fintype
    {D h q : ℕ} {ι : Type*} [Fintype ι]
    (S : Set (Fin D → ℚ))
    (forms : ι → Fin D → ℤ)
    (hforms : ∀ r i, |forms r i| ≤ (h : ℤ))
    (hforms_span : ∀ v ∈ S, ∃ r, (fun i => (forms r i : ℚ)) = v)
    {n : ℕ} (delta : Fin n → Fin D → ℤ)
    (hdelta : ∀ a i, |delta a i| ≤ (q : ℤ))
    (hdelta_span : ∀ a, (fun i => (delta a i : ℚ)) ∈ Submodule.span ℚ S) :
    Set.ncard (Set.range delta) ≤ (2 * D * h * q + 1) ^ Fintype.card ι := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let forms' : Fin (Fintype.card ι) → Fin D → ℤ := fun r => forms (e.symm r)
  have hforms' : ∀ r i, |forms' r i| ≤ (h : ℤ) := by
    intro r i
    exact hforms (e.symm r) i
  have hforms_span' : ∀ v ∈ S, ∃ r, (fun i => (forms' r i : ℚ)) = v := by
    intro v hv
    obtain ⟨r, hr⟩ := hforms_span v hv
    refine ⟨e r, ?_⟩
    simpa [forms'] using hr
  simpa [forms'] using
    bounded_span_projection_code_ncard_le S forms' hforms' hforms_span'
      delta hdelta hdelta_span

/-- The conditional dimension estimate expressed using the digit-rank
abbreviation. -/
theorem finrank_le_digitRank_of_zeroCoord {D : ℕ} (hD : 0 < D)
    (V : Submodule ℚ (Fin D → ℚ))
    (hV : ∀ v ∈ V, v ⟨0, hD⟩ = 0) :
    Module.finrank ℚ V ≤ digitRank V := by
  exact finrank_le_shiftedCarrySpace_of_zeroCoord hD V hV

/-- Digit rank is at most twice the dimension of the repeated-key carry space. -/
theorem finrank_shiftedCarrySpace_le {D : ℕ}
    (V : Submodule ℚ (Fin D → ℚ)) :
    Module.finrank ℚ (shiftedCarrySpace V) ≤ 2 * Module.finrank ℚ V := by
  have hsup := Submodule.finrank_add_le_finrank_add_finrank
    (V.map (shiftOne D)) (V.map (shiftTwo D))
  have hmap1 := Submodule.finrank_map_le (shiftOne D) V
  have hmap2 := Submodule.finrank_map_le (shiftTwo D) V
  dsimp [shiftedCarrySpace]
  calc
    _ ≤ Module.finrank ℚ (V.map (shiftOne D)) +
        Module.finrank ℚ (V.map (shiftTwo D)) := hsup
    _ ≤ Module.finrank ℚ V + Module.finrank ℚ V := Nat.add_le_add hmap1 hmap2
    _ = 2 * Module.finrank ℚ V := by omega

/-- The digit rank is also bounded by the ambient number of digit positions. -/
theorem finrank_shiftedCarrySpace_le_ambient {D : ℕ}
    (V : Submodule ℚ (Fin D → ℚ)) :
    Module.finrank ℚ (shiftedCarrySpace V) ≤ D := by
  calc
    Module.finrank ℚ (shiftedCarrySpace V) ≤ Module.finrank ℚ (Fin D → ℚ) :=
      Submodule.finrank_le _
    _ = D := by simp

/-- The lower bound `ρ ≤ R` does not hold for arbitrary subspaces: in one
digit, both truncated shifts vanish, even on the full carry space. -/
theorem digitRank_top_one_eq_zero :
    digitRank (⊤ : Submodule ℚ (Fin 1 → ℚ)) = 0 := by
  have h1 : shiftOne 1 = 0 := by
    ext x i
    fin_cases i
    simp [shiftOne]
  have h2 : shiftTwo 1 = 0 := by
    ext x i
    fin_cases i
    simp [shiftTwo]
  unfold digitRank shiftedCarrySpace
  rw [h1, h2]
  simp

/-- For the source's two truncated digit shifts, the digit rank has the
upper bounds `R ≤ 2ρ` and `R ≤ D`. A lower bound `ρ ≤ R` must use additional
structure of realized carry vectors. -/
theorem digitRank_upper_bounds {D : ℕ} (V : Submodule ℚ (Fin D → ℚ)) :
    digitRank V ≤ 2 * Module.finrank ℚ V ∧ digitRank V ≤ D := by
  exact ⟨finrank_shiftedCarrySpace_le V,
    finrank_shiftedCarrySpace_le_ambient V⟩

-- coord n = d[n-1]/q + ... + d[0]/q^n, for arbitrary dimension n.
def coord (q : K) (d : ℕ → K) : ℕ → K
  | 0 => 0
  | n+1 => (d n + coord q d n)/q

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem coord_step (q : K) (d : ℕ → K) (n : ℕ) (hq : q ≠ 0) :
    q*coord q d (n+1) = d n+coord q d n := by
  rw [coord, mul_div_cancel₀ _ hq]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem two_digit_identity (q : K) (d : ℕ → K) (n : ℕ) (hq : q ≠ 0) :
    q^2*coord q d (n+2) = q*d (n+1)+d n+coord q d n := by
  have h0 := coord_step q d n hq
  have h1 := coord_step q d (n + 1) hq
  calc
    q^2 * coord q d (n+2) = q * (q * coord q d (n+2)) := by ring
    _ = q * (d (n+1) + coord q d (n+1)) := by rw [h1]
    _ = q * d (n+1) + q * coord q d (n+1) := by ring
    _ = q * d (n+1) + d n + coord q d n := by rw [h0]; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Pointwise two-leading-digit expansion, including the initial coordinate
where the truncated remainder is zero. -/
theorem coord_two_digit_expansion (q : K) (d : ℕ → K) (i : ℕ)
    (hq : q ≠ 0) :
    q ^ 2 * coord q d (i + 1) = q * d i +
      if i = 0 then 0 else d (i - 1) + coord q d (i - 1) := by
  by_cases hi : i = 0
  · subst i
    simp [coord]
    field_simp [hq]
  · have hiPos : 0 < i := Nat.pos_of_ne_zero hi
    have hprev : i - 1 + 2 = i + 1 := by omega
    have hprev' : i - 1 + 1 = i := by omega
    have h := two_digit_identity q d (i - 1) hq
    rw [hprev, hprev'] at h
    simp [hi]
    simpa [add_assoc] using h

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Summing the two-leading-digit identity against arbitrary coefficients
preserves the two leading digit forms and the tail as separate linear forms.
This is the finite linear-functional version of the scalar expansion used by
the digit-rank certificate argument. -/
theorem two_digit_sum_identity (q : K) (d v : ℕ → K) (N : ℕ) (hq : q ≠ 0) :
    q^2 * (∑ n ∈ Finset.range N, v n * coord q d (n + 2)) =
      q * (∑ n ∈ Finset.range N, v n * d (n + 1)) +
        (∑ n ∈ Finset.range N, v n * d n) +
        (∑ n ∈ Finset.range N, v n * coord q d n) := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ n ∈ Finset.range N,
        (v n * (q * d (n + 1) + d n + coord q d n)) := by
          apply Finset.sum_congr rfl
          intro n hn
          calc
            q ^ 2 * (v n * coord q d (n + 2)) =
                v n * (q ^ 2 * coord q d (n + 2)) := by ring
            _ = v n * (q * d (n + 1) + d n + coord q d n) := by
              rw [two_digit_identity q d n hq]
    _ = ∑ n ∈ Finset.range N,
        (q * (v n * d (n + 1)) + v n * d n + v n * coord q d n) := by
          apply Finset.sum_congr rfl
          intro n hn
          ring
    _ = (∑ n ∈ Finset.range N, q * (v n * d (n + 1))) +
        (∑ n ∈ Finset.range N, v n * d n) +
        (∑ n ∈ Finset.range N, v n * coord q d n) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = _ := by
      rw [← Finset.mul_sum]

theorem balanced_coord (q : K) (d : ℕ → K) (hq : 1<q)
    (hd : ∀ i, -(q-1)/2 ≤ d i ∧ d i ≤ (q-1)/2) (n : ℕ) :
    -(1/2 : K) < coord q d n ∧ coord q d n < 1/2 := by
  have hqp : 0<q := by linarith
  induction n with
  | zero => norm_num [coord]
  | succ n ih =>
    rw [coord]
    constructor
    · apply (lt_div_iff₀ hqp).2; linarith [ih.1, (hd n).1]
    · apply (div_lt_iff₀ hqp).2; linarith [ih.2, (hd n).2]

/-- After removing the two leading base-q digits, the remaining finite
balanced expansion stays strictly inside the half-unit interval. This is the
scalar remainder estimate used by the digit-rank identities. -/
theorem two_digit_tail_bound (q : K) (d : ℕ → K) (hq : 1 < q)
    (hd : ∀ i, -(q-1)/2 ≤ d i ∧ d i ≤ (q-1)/2)
    (n : ℕ) :
    |q^2 * coord q d (n+2) - q * d (n+1) - d n| < (1/2 : K) := by
  have htwo := two_digit_identity q d n (ne_of_gt (by linarith : 0 < q))
  have heq : q^2 * coord q d (n+2) - q * d (n+1) - d n =
      coord q d n := by linarith [htwo]
  rw [heq, abs_lt]
  exact balanced_coord q d hq hd n

theorem return_digit_bound {q e x y H : K} (hq : 0 ≤ q)
    (hx : |x| ≤ H) (hy : |y| ≤ H) (he : e=q*y-x) :
    |e| ≤ (q+1)*H := by
  rw [he, abs_le]
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  constructor <;> nlinarith [hx'.1, hx'.2,
    mul_le_mul_of_nonneg_left hy'.1 hq,
    mul_le_mul_of_nonneg_left hy'.2 hq]

-- The same digit forms determine all forms in their span. This does not
-- assume that arbitrary row data are geometrically realized by a progression.
omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem forms_determine_span {M : Type*} [AddCommGroup M] [Module K M]
    (S : Set M) (f g : M →ₗ[K] K) (h : ∀ v∈S, f v=g v)
    {v : M} (hv : v∈Submodule.span K S) : f v=g v := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y hx hy ihx ihy => simp [ihx, ihy]
  | smul a x hx ih => simp [ih]
/-- The leading digit form is uniquely recoverable from an approximation
whose total error is strictly below half the base. This is the injectivity
step of the digit encoding in Lemma C*. -/
theorem leading_form_unique (q x : ℝ) (u v : ℤ) (hq : 0 < q)
    (hu : |x - q * (u : ℝ)| < q / 2)
    (hv : |x - q * (v : ℝ)| < q / 2) : u = v := by
  have h : |((u - v : ℤ) : ℝ)| < 1 := by
    have hp : |q * ((u - v : ℤ) : ℝ)| < q := by
      have hrew : q * ((u - v : ℤ) : ℝ) = (x - q * (v : ℝ)) - (x - q * (u : ℝ)) := by
        push_cast; ring
      rw [hrew]
      exact (abs_sub _ _).trans_lt (by linarith)
    rw [abs_mul, abs_of_pos hq] at hp
    nlinarith [hp, hq]
  have hz : |u - v| < (1 : ℤ) := by exact_mod_cast h
  have := abs_lt.mp hz
  omega

/-- The exact 247251/2000000 split used by the rich digit-rank estimate works
uniformly for every integral rank `R` between zero and the ambient dimension.
The two rank costs sum to `2c`, leaving the same positive slack in both
certificate and progression-count cases. -/
theorem oneNinth_rich_rank_margin {D R : ℕ} (hD : 0 < D) (hR : R ≤ D) :
    let κ : ℚ := (R : ℚ) / (D : ℚ)
    let ν : ℚ := 2 - κ
    let μ : ℚ := ((2047999987 / 4096000000 : ℚ) * (2047999997 / 4096000000) - 2 * (4194303967198445607 / 33554432000000000000 : ℚ)) / 2
    let θ : ℚ := (κ * (4194303967198445607 / 33554432000000000000 : ℚ) + (2047999987 / 4096000000 : ℚ) * (2047999997 / 4096000000) - ν * (4194303967198445607 / 33554432000000000000 : ℚ)) /
      (2 * (2047999997 / 4096000000 : ℚ))
    0 < μ ∧ 0 < θ ∧ θ < 2047999987 / 4096000000 ∧
      (2047999997 / 4096000000 : ℚ) * θ - κ * (4194303967198445607 / 33554432000000000000 : ℚ) = μ ∧
      (2047999997 / 4096000000 : ℚ) * (2047999987 / 4096000000 - θ) - ν * (4194303967198445607 / 33554432000000000000 : ℚ) = μ ∧
      μ = 1 / 1000000000000 := by
  dsimp
  have hDc : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  have hRc : (R : ℚ) ≤ (D : ℚ) := by exact_mod_cast hR
  have hκ : 0 ≤ (R : ℚ) / (D : ℚ) :=
    div_nonneg (by positivity) hDc.le
  have hκ' : (R : ℚ) / (D : ℚ) ≤ 1 := by
    rw [div_le_iff₀ hDc]
    simpa using hRc
  have hmargin : 2 * (4194303967198445607 / 33554432000000000000 : ℚ) < (2047999987 / 4096000000 : ℚ) * (2047999997 / 4096000000) := by norm_num
  have hsplit := rank_split_margin (2047999997 / 4096000000 : ℚ) (2047999987 / 4096000000) (4194303967198445607 / 33554432000000000000 : ℚ)
    ((R : ℚ) / (D : ℚ)) (by norm_num) (by norm_num) hmargin hκ hκ'
  rcases hsplit with ⟨hμ, hθ, hθγ, hcert, hcount⟩
  exact ⟨hμ, hθ, hθγ, hcert, hcount, by norm_num⟩

/-- The 247251/2000000 rank split retains a strict margin even after paying the
actual scale slack `β α` in the certificate and progression counts, where
`α = 4194303967198445607/100663296000000000000 + 1/100000000` bounds `log q` and `β = 100000001/100000000` bounds the dimension, with tail exponent `b = 489/1000`.
This is the scalar inequality needed before summing rank strata. -/
theorem oneNinth_rank_margin_after_scale_slack {κ : ℚ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    let γ : ℚ := 2047999987 / 4096000000
    let b : ℚ := 2047999997 / 4096000000
    let α : ℚ := 4194303967198445607 / 33554432000000000000 + 1 / 100000000000000
    let β : ℚ := 100000000000001 / 100000000000000
    let θ : ℚ := (κ * (4194303967198445607 / 33554432000000000000 : ℚ) + γ * b - (2 - κ) * (4194303967198445607 / 33554432000000000000 : ℚ)) /
      (2 * b)
    b * θ - β * α * κ > 3 / 10000000000000 ∧
      b * (γ - θ) - β * α * (2 - κ) > 3 / 10000000000000 := by
  dsimp
  norm_num [div_eq_mul_inv]
  constructor <;> nlinarith

/-- The same uniform ranked budget remains positive after the `1/100000`
logarithmic loss in the Bernoulli-tail estimate. -/
theorem oneNinth_rank_margin_with_tail_loss {κ : ℚ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    let γ : ℚ := 2047999987 / 4096000000
    let b : ℚ := 2047999997 / 4096000000
    let δ : ℚ := 1 / 1000000000000
    let α : ℚ := 4194303967198445607 / 33554432000000000000 + 1 / 100000000000000
    let β : ℚ := 100000000000001 / 100000000000000
    let θ : ℚ := (κ * (4194303967198445607 / 33554432000000000000 : ℚ) + γ * b - (2 - κ) * (4194303967198445607 / 33554432000000000000 : ℚ)) /
      (2 * b)
    (b - δ) * θ - β * α * κ > 3 / 10000000000000 ∧
      (b - δ) * (γ - θ) - β * α * (2 - κ) > 3 / 10000000000000 := by
  dsimp
  norm_num [div_eq_mul_inv]
  constructor <;> nlinarith

end OAI.QuantitativeVanDerWaerden.DigitRank


