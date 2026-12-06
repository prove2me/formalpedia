-- Prove2me | solution 1 for PvsNP.nilpotent_ideal_truncates_ordered_perturbation_products
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:55:26.613892+00:00
-- url     : https://prove2.me/submissions/161a2217-65d2-4c71-8ec3-a7f3e430a04f

import Mathlib

namespace PvsNP.MovingGaugeFeedback

section Mixed

variable {S : Type*}

/-- Each summand chooses a baseline factor or a correction at each position. -/
def mixedChoices (pairs : List (S × S)) : List (List (Bool × S)) :=
  match pairs with
  | [] => [[]]
  | (base, error) :: rest =>
    (mixedChoices rest).map ((false, base) :: ·) ++
    (mixedChoices rest).map ((true, error) :: ·)

theorem mixedChoices_eq_foldr (pairs : List (S × S)) :
    mixedChoices pairs = pairs.foldr
      (fun pair tails => tails.map ((false, pair.1) :: ·) ++
        tails.map ((true, pair.2) :: ·)) [[]] := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
      obtain ⟨base, error⟩ := pair
      simp only [mixedChoices, List.foldr_cons, ih]

def correctionCount (word : List (Bool × S)) : ℕ :=
  word.countP Prod.fst

variable [Semiring S]

def wordValue (word : List (Bool × S)) : S := (word.map Prod.snd).prod

private theorem mul_sum' (a : S) (items : List S) :
    a * items.sum = (items.map (a * ·)).sum := by
  induction items with
  | nil => simp
  | cons value rest ih => simp [mul_add, ih]

theorem mixed_expansion (pairs : List (S × S)) :
    (pairs.map (fun p => p.1 + p.2)).prod = ((mixedChoices pairs).map wordValue).sum := by
  induction pairs with
  | nil => simp [mixedChoices, wordValue]
  | cons p rest ih =>
      obtain ⟨base, error⟩ := p
      simp only [List.map_cons, List.prod_cons, mixedChoices, List.map_append,
        List.sum_append, List.map_map]
      rw [ih, add_mul, mul_sum', mul_sum']
      simp only [List.map_map]
      rfl

/-- Between marked errors an arbitrary baseline factor still has degree zero. -/
theorem mixed_grade (grade : ℕ → S → Prop)
    (unit : grade 0 1)
    (mul_grade : ∀ {a b p q}, grade a p → grade b q → grade (a+b) (p*q))
    (pairs : List (S × S))
    (each : ∀ pair ∈ pairs, grade 0 pair.1 ∧ grade 1 pair.2)
    (word : List (Bool × S)) (membership : word ∈ mixedChoices pairs) :
    grade (correctionCount word) (wordValue word) := by
  induction pairs generalizing word with
  | nil =>
      simp [mixedChoices] at membership
      subst word
      exact unit
  | cons pair rest ih =>
      obtain ⟨base, error⟩ := pair
      have tailEach : ∀ pair ∈ rest, grade 0 pair.1 ∧ grade 1 pair.2 :=
        fun p hp => each p (List.mem_cons_of_mem _ hp)
      have factors := each (base, error) List.mem_cons_self
      rw [mixedChoices, List.mem_append] at membership
      rcases membership with h | h
      · obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp h
        simpa [correctionCount, wordValue, List.countP_cons] using
          mul_grade factors.1 (ih tailEach tail ht)
      · obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp h
        simpa [correctionCount, wordValue, List.countP_cons, Nat.add_comm] using
          mul_grade factors.2 (ih tailEach tail ht)

private theorem sum_keep_zeros (items : List (List (Bool × S))) (keep : List (Bool × S) → Bool)
    (zeroOutside : ∀ item ∈ items, keep item = false → wordValue item = 0) :
    (items.map wordValue).sum = ((items.filter keep).map wordValue).sum := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      have tail := ih (fun w hw => zeroOutside w (List.mem_cons_of_mem _ hw))
      cases h : keep item
      · simp [h, zeroOutside item List.mem_cons_self h, tail]
      · simp [h, tail]

/-- For a multiplicative filtration ending in zero, only words with fewer
marked errors than the vanishing degree contribute to an ordered product. -/
theorem mixed_product_truncates (grade : ℕ → S → Prop)
    (unit : grade 0 1)
    (mul_grade : ∀ {a b p q}, grade a p → grade b q → grade (a+b) (p*q))
    (vanishAt : ℕ) (vanish : ∀ {n p}, vanishAt ≤ n → grade n p → p = 0)
    (pairs : List (S × S))
    (each : ∀ pair ∈ pairs, grade 0 pair.1 ∧ grade 1 pair.2) :
    (pairs.map (fun pair => pair.1 + pair.2)).prod =
      (((mixedChoices pairs).filter fun word => decide (correctionCount word < vanishAt)).map
        wordValue).sum := by
  rw [mixed_expansion]
  apply sum_keep_zeros
  intro word hword h
  apply vanish (by simpa using h)
  exact mixed_grade grade unit mul_grade pairs each word hword

/-- A nilpotent two-sided ideal controls corrections to arbitrary, even
singular, baseline actions in the ambient semiring. -/
theorem nilpotent_ideal_truncates (errors : Ideal S) [errors.IsTwoSided]
    (vanishAt : ℕ) (nilpotent : errors ^ vanishAt = ⊥)
    (pairs : List (S × S)) (each : ∀ pair ∈ pairs, pair.2 ∈ errors) :
    (pairs.map (fun pair => pair.1 + pair.2)).prod =
      (((mixedChoices pairs).filter fun word => decide (correctionCount word < vanishAt)).map
        wordValue).sum := by
  refine mixed_product_truncates (fun n p => p ∈ errors ^ n) ?_ ?_ vanishAt ?_ pairs ?_
  · simp [Submodule.pow_zero]
  · intro a b p q hp hq
    rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul hp hq
  · intro n p hn hp
    have subset : errors ^ n ≤ errors ^ vanishAt := Ideal.pow_le_pow_right hn
    have member := subset hp
    simpa [nilpotent] using member
  · intro pair hp
    simp [Submodule.pow_zero, Submodule.pow_one, each pair hp]

end Mixed

end PvsNP.MovingGaugeFeedback

theorem solution {S : Type} [Semiring S] (errors : Ideal S) [errors.IsTwoSided]
    (vanishAt : ℕ) (nilpotent : errors ^ vanishAt = ⊥)
    (pairs : List (S × S)) (each : ∀ pair ∈ pairs, pair.2 ∈ errors) :
    let choices := pairs.foldr
      (fun pair tails => tails.map ((false, pair.1) :: ·) ++
        tails.map ((true, pair.2) :: ·)) ([[]] : List (List (Bool × S)))
    (pairs.map (fun pair => pair.1 + pair.2)).prod =
      ((choices.filter fun word => decide (word.countP Prod.fst < vanishAt)).map
        (fun word => (word.map Prod.snd).prod)).sum := by
  dsimp only
  rw [← PvsNP.MovingGaugeFeedback.mixedChoices_eq_foldr]
  exact PvsNP.MovingGaugeFeedback.nilpotent_ideal_truncates errors vanishAt nilpotent pairs each
