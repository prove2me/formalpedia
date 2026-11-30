-- Prove2me | solution 1 for FourBlockIP.Prop12.binary_forcing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:16:07.350132+00:00
-- url     : https://prove2.me/submissions/e1b82b67-cc38-4cb4-a1ab-de3dac87793f

import Mathlib

theorem solution (n : ℕ) (x u : Fin (n + 1) → ℕ) (hx : ∀ i, x i ≤ 1) (hu : ∀ i, u i ≤ 1)
    (h : ∀ i, 2 * x i = u i + u (finRotate (n + 1) i)) :
    (∀ i, x i = 0 ∧ u i = 0) ∨ (∀ i, x i = 1 ∧ u i = 1) := by
  have hloc : ∀ i, u i = x i ∧ u (finRotate (n + 1) i) = x i := by
    intro i
    have := h i; have := hx i; have := hu i; have := hu (finRotate (n + 1) i)
    omega
  have hconst : ∀ j : ℕ, (hj : j < n + 1) → u ⟨j, hj⟩ = u 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hj' : j < n + 1 := by omega
      have hrot : finRotate (n + 1) ⟨j, hj'⟩ = ⟨j + 1, hj⟩ := by
        exact finRotate_of_lt (by omega)
      have h1 := hloc ⟨j, hj'⟩
      rw [hrot] at h1
      rw [h1.2, ← h1.1, ih hj']
  have hu0 := hu 0
  have hall : ∀ i, u i = u 0 ∧ x i = u 0 := by
    intro i
    have hi := hconst i.val i.isLt
    refine ⟨hi, ?_⟩
    rw [← (hloc i).1]; exact hi
  rcases Nat.lt_or_ge (u 0) 1 with h0 | h0
  · left; intro i; have := hall i; omega
  · right; intro i; have := hall i; omega
