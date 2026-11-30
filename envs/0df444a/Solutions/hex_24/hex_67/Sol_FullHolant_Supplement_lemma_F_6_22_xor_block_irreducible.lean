-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_22_xor_block_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:45:11.666435+00:00
-- url     : https://prove2.me/submissions/e43f9604-4721-4c16-a4eb-eb635288aca1

import Mathlib

set_option autoImplicit false

theorem solution :
    (∀ (n : ℕ) (T : (Fin n → Bool) → ℂ) (z : Fin n → Bool),
      T z ≠ 0 → T (fun i => !z i) ≠ 0 →
      (∀ x, T x ≠ 0 → x = z ∨ x = fun i => !z i) →
      ∀ S : Finset (Fin n), (∃ i, i ∈ S) → (∃ j, j ∉ S) →
      ¬ ∃ f g : (Fin n → Bool) → ℂ, (∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) ∧
        (∀ x y, (∀ i, i ∉ S → x i = y i) → g x = g y) ∧ ∀ x, T x = f x * g x) ∧
    (∀ (B₁ B₂ : Bool → Bool → ℂ) (ξ : Bool),
      (∀ u v, B₁ u v = 0 ↔ u = v) → (∀ u v, B₂ u v = 0 ↔ u = v) →
      ∀ S : Finset (Fin 4), (∃ i, i ∈ S) → (∃ j, j ∉ S) →
      ¬ ∃ f g : (Fin 4 → Bool) → ℂ, (∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) ∧
        (∀ x y, (∀ i, i ∉ S → x i = y i) → g x = g y) ∧
        ∀ x, B₁ (x 0) (x 1) * B₂ (x 2) (x 3) * (if (x 0 ^^ x 2) = ξ then 1 else 0) =
          f x * g x) := by
  have part1 : ∀ (n : ℕ) (T : (Fin n → Bool) → ℂ) (z : Fin n → Bool),
      T z ≠ 0 → T (fun i => !z i) ≠ 0 →
      (∀ x, T x ≠ 0 → x = z ∨ x = fun i => !z i) →
      ∀ S : Finset (Fin n), (∃ i, i ∈ S) → (∃ j, j ∉ S) →
      ¬ ∃ f g : (Fin n → Bool) → ℂ, (∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) ∧
        (∀ x y, (∀ i, i ∉ S → x i = y i) → g x = g y) ∧ ∀ x, T x = f x * g x := by
    intro n T z hz hzc hsupp S ⟨i, hi⟩ ⟨j, hj⟩ ⟨f, g, hf, hg, hT⟩
    classical
    set w : Fin n → Bool := fun k => if k ∈ S then z k else !z k with hw
    have hfz : f z ≠ 0 := by
      have := hz; rw [hT] at this; exact left_ne_zero_of_mul this
    have hgz : g (fun k => !z k) ≠ 0 := by
      have := hzc; rw [hT] at this; exact right_ne_zero_of_mul this
    have hfw : f w = f z := hf w z (fun k hk => by simp [hw, hk])
    have hgw : g w = g (fun k => !z k) := hg w _ (fun k hk => by simp [hw, hk])
    have hTw : T w ≠ 0 := by rw [hT, hfw, hgw]; exact mul_ne_zero hfz hgz
    rcases hsupp w hTw with h | h
    · have := congrFun h j
      simp [hw, hj] at this
    · have := congrFun h i
      simp [hw, hi] at this
  refine ⟨part1, ?_⟩
  intro B₁ B₂ ξ hB₁ hB₂ S hS1 hS2
  have d1 : ∀ u, B₁ u u = 0 := fun u => (hB₁ u u).mpr rfl
  have d2 : ∀ u, B₂ u u = 0 := fun u => (hB₂ u u).mpr rfl
  have o1 : ∀ u, B₁ u (!u) ≠ 0 := fun u h => by cases u <;> simp at h <;> simp [hB₁] at h
  have o2 : ∀ u, B₂ u (!u) ≠ 0 := fun u h => by cases u <;> simp at h <;> simp [hB₂] at h
  have o1' : B₁ false true ≠ 0 := o1 false
  have o1'' : B₁ true false ≠ 0 := o1 true
  have o2' : B₂ false true ≠ 0 := o2 false
  have o2'' : B₂ true false ≠ 0 := o2 true
  apply part1 4 _ ![false, true, ξ, !ξ]
  · cases ξ <;> simp [o1', o2', o2'']
  · cases ξ <;> simp [o1'', o2', o2'']
  · intro x hx
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Bool, x = ![a, b, c, d] :=
      ⟨x 0, x 1, x 2, x 3, by ext i; fin_cases i <;> rfl⟩
    cases ξ <;> cases a <;> cases b <;> cases c <;> cases d <;>
      simp [d1, d2] at hx ⊢ <;> first | (left; decide) | (right; decide) | decide | (funext i; fin_cases i <;> simp)
  · exact hS1
  · exact hS2
