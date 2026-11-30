-- Prove2me | solution 1 for IDPDilation.proposition_23_unique_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:40:28.652408+00:00
-- url     : https://prove2.me/submissions/b6aae9a1-7d61-4776-bee4-d2a1fad0ad33

import Mathlib

theorem solution (Γ i M : ℕ) (hi1 : 1 ≤ i) (hiΓ : i ≤ Γ) (x : Fin Γ → ℕ)
    (h1 : ∑ j : Fin Γ, ((j : ℕ) + 1) * x j = M * i)
    (h2 : ∑ j : Fin Γ, ((j : ℕ) + 1) ^ 2 * x j = M * i ^ 2)
    (hlow : ∀ j : Fin Γ, (j : ℕ) + 1 < i → x j = 0) :
    ∀ j : Fin Γ, x j = if (j : ℕ) + 1 = i then M else 0 := by
  have hmom : ∑ j : Fin Γ, (((j : ℕ) + 1 : ℤ) * (((j : ℕ) + 1 : ℤ) - i) * (x j : ℤ)) = 0 := by
    have e1 : ∑ j : Fin Γ, (((j : ℕ) + 1 : ℤ) * (x j : ℤ)) = M * i := by exact_mod_cast h1
    have e2 : ∑ j : Fin Γ, (((j : ℕ) + 1 : ℤ) ^ 2 * (x j : ℤ)) = M * i ^ 2 := by exact_mod_cast h2
    have : ∑ j : Fin Γ, (((j : ℕ) + 1 : ℤ) * (((j : ℕ) + 1 : ℤ) - i) * (x j : ℤ)) =
        ∑ j : Fin Γ, (((j : ℕ) + 1 : ℤ) ^ 2 * (x j : ℤ)) - (i : ℤ) * ∑ j : Fin Γ, (((j : ℕ) + 1 : ℤ) * (x j : ℤ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [this, e1, e2]; ring
  have hnn : ∀ j : Fin Γ, 0 ≤ (((j : ℕ) + 1 : ℤ) * (((j : ℕ) + 1 : ℤ) - i) * (x j : ℤ)) := by
    intro j
    by_cases hj : (j : ℕ) + 1 < i
    · rw [hlow j hj]; simp
    · push Not at hj
      have : (0 : ℤ) ≤ ((j : ℕ) + 1 : ℤ) - i := by omega
      positivity
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hmom
  have hsupp : ∀ j : Fin Γ, (j : ℕ) + 1 ≠ i → x j = 0 := by
    intro j hj
    by_cases hj' : (j : ℕ) + 1 < i
    · exact hlow j hj'
    · have hz := hzero j (Finset.mem_univ _)
      have hpos : (0 : ℤ) < ((j : ℕ) + 1 : ℤ) * (((j : ℕ) + 1 : ℤ) - i) := by
        apply mul_pos <;> omega
      have : (x j : ℤ) = 0 := by
        rcases mul_eq_zero.mp hz with h | h
        · exact absurd h hpos.ne'
        · exact h
      exact_mod_cast this
  let j0 : Fin Γ := ⟨i - 1, by omega⟩
  have hM : M * i = i * x j0 := by
    rw [← h1, Finset.sum_eq_single j0]
    · simp [j0]; left; omega
    · intro j _ hj
      have : (j : ℕ) + 1 ≠ i := by
        intro h; apply hj; ext; simp [j0]; omega
      rw [hsupp j this, mul_zero]
    · simp
  have hx0 : x j0 = M := by
    have : i * x j0 = i * M := by rw [← hM, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  intro j
  split_ifs with h
  · have : j = j0 := by ext; simp [j0]; omega
    rw [this, hx0]
  · exact hsupp j h
