-- Prove2me | solution 1 for IDPDilation.proposition_23_expensive_columns
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:26:47.267654+00:00
-- url     : https://prove2.me/submissions/cfa25a20-f19a-4c64-8223-4244bd818d7d

import Mathlib

theorem solution (Γ i L : ℕ) (hL : 1 ≤ L) (hi : i ≤ Γ) (x : Fin Γ → ℕ)
    (hcost : ∑ k : Fin Γ, L ^ (Γ - ((k : ℕ) + 1)) * x k < L * L ^ (Γ - i)) :
    ∀ j : Fin Γ, (j : ℕ) + 1 < i → x j = 0 := by
  intro j hj
  by_contra hx
  have hx1 : 1 ≤ x j := Nat.one_le_iff_ne_zero.mpr hx
  have hterm : L ^ (Γ - ((j : ℕ) + 1)) * x j ≤ ∑ k : Fin Γ, L ^ (Γ - ((k : ℕ) + 1)) * x k :=
    Finset.single_le_sum (f := fun k : Fin Γ => L ^ (Γ - ((k : ℕ) + 1)) * x k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hpow : L * L ^ (Γ - i) ≤ L ^ (Γ - ((j : ℕ) + 1)) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hL (by omega)
  have : L ^ (Γ - ((j : ℕ) + 1)) ≤ L ^ (Γ - ((j : ℕ) + 1)) * x j := Nat.le_mul_of_pos_right _ hx1
  omega
