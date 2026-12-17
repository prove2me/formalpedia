-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a154138
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:32:14.26517+00:00
-- url     : https://prove2.me/submissions/7ec89da8-c7ad-4776-942e-77dceef13a7e

import Mathlib
import Definitions.hex_d9.hex_67.Def_Sublemma_Rem_oeis_a154138

set_option autoImplicit false

open Problem
open PowerSeries

namespace Problem

open PowerSeries

def XY : ℕ → ℕ × ℕ
  | 0 => (3, 2)
  | 1 => (7, 3)
  | j + 2 => (3 * (XY j).1 + 8 * (XY j).2, (XY j).1 + 3 * (XY j).2)

theorem pell : ∀ j, (XY j).1 ^ 2 + 23 = 8 * (XY j).2 ^ 2
  | 0 | 1 => rfl
  | j + 2 => by have := pell j; simp only [XY]; nlinarith

theorem odd_X : ∀ j, (XY j).1 % 2 = 1
  | 0 | 1 => rfl
  | j + 2 => by have := odd_X j; simp only [XY]; omega

theorem mono : ∀ j, (XY j).1 < (XY (j + 1)).1 ∧ (XY j).2 < (XY (j + 1)).2
  | 0 | 1 => by decide
  | j + 2 => by have := mono j; simp only [XY]; omega

theorem complete (Y : ℕ) : ∀ X : ℕ, X ^ 2 + 23 = 8 * Y ^ 2 → ∃ j, XY j = (X, Y) := by
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
    intro X h
    rcases Nat.lt_or_ge Y 6 with hY | hY
    · have hX : X < 17 := by nlinarith
      interval_cases Y <;> interval_cases X <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | omega
    · have h1 : 8 * Y < 3 * X := by nlinarith
      have h3 : X < 3 * Y := by nlinarith
      obtain ⟨j, hj⟩ := ih (3 * Y - X) (by omega) (3 * X - 8 * Y) (by
        zify [h1.le, h3.le]; nlinarith)
      exact ⟨j + 2, by simp only [XY, hj]; ext <;> simp <;> omega⟩

def f (j : ℕ) : ℕ := (XY j).1 / 2

theorem key (k m : ℕ) : 3 + k * (k + 1) / 2 = m ^ 2 ↔ (2 * k + 1) ^ 2 + 23 = 8 * m ^ 2 := by
  have := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  rw [show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]
  generalize k * (k + 1) / 2 = T at *
  generalize k * (k + 1) = U at *
  generalize m ^ 2 = M
  omega

theorem P_f (j : ℕ) : P (f j) :=
  ⟨_, (key _ _).2 (by rw [show 2 * f j + 1 = (XY j).1 by have := odd_X j; unfold f; omega]; exact pell j)⟩

theorem f_strictMono : StrictMono f := strictMono_nat_of_lt_succ fun j => by
  have := (mono j).1; have := odd_X j; have := odd_X (j + 1); unfold f; omega

theorem nth_eq (j : ℕ) : Nat.nth P j = f j := by
  have hS : ∀ n : ℕ, n ∈ { n : ℕ | ∀ hf : Set.Finite (Set.ofPred P), n < hf.toFinset.card } :=
    fun n hf => absurd hf (Set.infinite_of_injective_forall_mem f_strictMono.injective P_f)
  refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := P) f (fun k hk => ?_) (fun i _ => P_f i)
    (fun i _ j _ hij => f_strictMono hij) (hS j)).symm
  obtain ⟨m, hm⟩ := hk
  obtain ⟨j, hj⟩ := complete m _ ((key k m).1 hm)
  exact ⟨j, hS j, by rw [f, hj]; omega⟩

theorem f_rec (j : ℕ) : (f (j + 4) : ℤ) = 6 * f (j + 2) - f j + 2 := by
  have h : (XY (j + 4)).1 + (XY j).1 = 6 * (XY (j + 2)).1 := by simp only [XY]; ring
  have := odd_X j; have := odd_X (j + 2); have := odd_X (j + 4)
  unfold f
  omega

theorem recurrence (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = a (n - 1) + 6 * a (n - 2) - 6 * a (n - 3) - a (n - 4) + a (n - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  simp only [a, nth_eq]
  simp
  have : (f (m + 5) : ℤ) = _ := f_rec (m + 1)
  linarith [f_rec m]

theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    ((1 - X) * (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1)) =
      X * (1 + 2 * X + 3 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) := by
  set A : ℚ⟦X⟧ := PowerSeries.mk _ with hA
  rw [show A * ((1 - X) * (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1)) =
      A - A * X ^ 1 - C 6 * (A * X ^ 2) + C 6 * (A * X ^ 3) + A * X ^ 4 - A * X ^ 5 by
      rw [map_ofNat]; ring,
    show (X * (1 + 2 * X + 3 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) : ℚ⟦X⟧) =
      X ^ 1 + X ^ 2 * C 2 + X ^ 3 * C 3 - X ^ 4 * C 2 - X ^ 5 * C 2 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', hA, coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> simp [a, nth_eq, f, XY] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have h := congrArg (Int.cast : ℤ → ℚ) (recurrence (m + 6) (by omega))
    push_cast at h
    simp at h ⊢
    linear_combination h

end Problem

theorem solution :
    (∀ n : ℕ, 5 < n →
      (a n : ℤ) = a (n - 1) + 6 * a (n - 2) - 6 * a (n - 3) - a (n - 4) + a (n - 5)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      ((1 - X) * (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1)) =
        X * (1 + 2 * X + 3 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) :=
  ⟨Problem.recurrence, Problem.gf⟩
