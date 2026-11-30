-- Prove2me | solution 1 for CollatzShortcutParity.parityVector_injective_below
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T01:35:49.605225+00:00
-- url     : https://prove2.me/submissions/d0069472-8ff7-4683-8d76-71959420797a

import Mathlib
import Definitions.hex_22.hex_a9.Def_CollatzShortcutParity

namespace CollatzShortcutParity

/-- The parity vector of length `j + 1` is the parity of `n` followed by that of `T n`. -/
theorem parityVector_succ (j n : ℕ) :
    parityVector (j + 1) n = decide (n % 2 = 1) :: parityVector j (T n) := by
  unfold parityVector
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  all_goals rfl

theorem two_mul_T_even {n : ℕ} (h : n % 2 = 0) : n = 2 * T n := by
  simp only [T, h, if_true]
  omega

theorem two_mul_T_odd {n : ℕ} (h : n % 2 = 1) : 2 * T n = 3 * n + 1 := by
  have h' : ¬ n % 2 = 0 := by omega
  simp only [T, h', if_false]
  omega

/-- Equal parity vectors of length `j` force congruence modulo `2^j`. -/
theorem dvd_sub_of_parityVector_eq (j : ℕ) :
    ∀ x y : ℕ, parityVector j x = parityVector j y → (2 : ℤ) ^ j ∣ (x : ℤ) - y := by
  induction j with
  | zero => intro x y _; simp
  | succ j ih =>
    intro x y h
    rw [parityVector_succ, parityVector_succ] at h
    obtain ⟨hp, hv⟩ := List.cons.inj h
    obtain ⟨k, hk⟩ := ih (T x) (T y) hv
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hy : y % 2 = 0 := by
        rw [hx] at hp
        by_contra hy
        have hy1 : y % 2 = 1 := by omega
        rw [hy1] at hp
        simp at hp
      have ex := two_mul_T_even hx
      have ey := two_mul_T_even hy
      refine ⟨k, ?_⟩
      have ex' : (x : ℤ) = 2 * (T x : ℤ) := by exact_mod_cast ex
      have ey' : (y : ℤ) = 2 * (T y : ℤ) := by exact_mod_cast ey
      rw [ex', ey', pow_succ]
      linear_combination 2 * hk
    · have hy : y % 2 = 1 := by
        rw [hx] at hp
        by_contra hy
        have hy0 : y % 2 = 0 := by omega
        rw [hy0] at hp
        simp at hp
      have ex := two_mul_T_odd hx
      have ey := two_mul_T_odd hy
      have ex' : 2 * (T x : ℤ) = 3 * x + 1 := by exact_mod_cast ex
      have ey' : 2 * (T y : ℤ) = 3 * y + 1 := by exact_mod_cast ey
      have h3 : (2 : ℤ) ^ (j + 1) ∣ 3 * ((x : ℤ) - y) :=
        ⟨k, by rw [pow_succ]; linear_combination ey' - ex' + 2 * hk⟩
      have hc : IsCoprime ((2 : ℤ) ^ (j + 1)) 3 := by
        have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
        exact h23.pow_left
      exact hc.dvd_of_dvd_mul_left h3

/-- **Terras's lemma.** Two integers in `[0, 2^j)` with the same shortcut parity vector of
length `j` are equal. -/
theorem parityVector_injective_below (j x y : ℕ) (hx : x < 2 ^ j) (hy : y < 2 ^ j)
    (h : parityVector j x = parityVector j y) : x = y := by
  have hd := dvd_sub_of_parityVector_eq j x y h
  have hx' : (x : ℤ) < 2 ^ j := by exact_mod_cast hx
  have hy' : (y : ℤ) < 2 ^ j := by exact_mod_cast hy
  have h0 : (x : ℤ) - y = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hd
    rw [abs_lt]
    constructor <;> linarith
  omega

/-- A small example: the parity vectors of length `2` of `0, 1, 2, 3` are pairwise distinct. -/
theorem parityVector_example :
    parityVector 2 0 = [false, false] ∧ parityVector 2 1 = [true, false] ∧
      parityVector 2 2 = [false, true] ∧ parityVector 2 3 = [true, true] := by
  decide

end CollatzShortcutParity

open CollatzShortcutParity in
theorem solution (j x y : ℕ) (hx : x < 2 ^ j) (hy : y < 2 ^ j)
    (h : parityVector j x = parityVector j y) : x = y :=
  parityVector_injective_below j x y hx hy h
