-- Prove2me | solution 1 for Suzuki2026.clifford_relations
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:01:51.320103+00:00
-- url     : https://prove2.me/submissions/60a0c4a3-5f65-4de4-a669-0fbe629eb152

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

open Matrix

namespace SuzukiAux
open Suzuki2026

variable {n : ℕ}

theorem flip_apply_self (x : Bits n) (i : Fin n) : flip x i i = !x i := by
  simp [Suzuki2026.flip]

theorem flip_apply_ne (x : Bits n) {i k : Fin n} (h : k ≠ i) : flip x i k = x k := by
  simp [Suzuki2026.flip, Function.update_of_ne h]

theorem flip_flip (x : Bits n) (i : Fin n) : flip (flip x i) i = x := by
  funext k
  by_cases h : k = i
  · subst h; rw [flip_apply_self, flip_apply_self]; simp
  · rw [flip_apply_ne _ h, flip_apply_ne _ h]

theorem flip_comm (x : Bits n) (i j : Fin n) : flip (flip x j) i = flip (flip x i) j := by
  funext k
  by_cases hi : k = i
  · subst hi
    by_cases hj : k = j
    · subst hj; rfl
    · rw [flip_apply_self, flip_apply_ne _ hj, flip_apply_ne _ hj, flip_apply_self]
  · by_cases hj : k = j
    · subst hj
      rw [flip_apply_ne _ hi, flip_apply_self, flip_apply_self, flip_apply_ne _ hi]
    · rw [flip_apply_ne _ hi, flip_apply_ne _ hj, flip_apply_ne _ hj, flip_apply_ne _ hi]

theorem eq_flip_iff (x y : Bits n) (i : Fin n) : y = flip x i ↔ x = flip y i := by
  constructor
  · rintro rfl; rw [flip_flip]
  · rintro rfl; rw [flip_flip]

theorem eta_flip_of_le (i j : Fin n) (x : Bits n) (h : i ≤ j) :
    eta i (flip x j) = eta i x := by
  unfold eta prefixOnes
  congr 2
  apply Finset.filter_congr
  intro k _
  constructor
  · rintro ⟨hk, hx⟩
    exact ⟨hk, by rwa [flip_apply_ne _ (ne_of_lt (lt_of_lt_of_le hk h))] at hx⟩
  · rintro ⟨hk, hx⟩
    exact ⟨hk, by rwa [flip_apply_ne _ (ne_of_lt (lt_of_lt_of_le hk h))]⟩

theorem eta_flip_of_lt (i j : Fin n) (x : Bits n) (h : j < i) :
    eta i (flip x j) = - eta i x := by
  unfold eta prefixOnes
  cases hx : x j
  · have hset : (Finset.univ.filter (fun k : Fin n => k < i ∧ flip x j k = true)) =
        insert j (Finset.univ.filter (fun k : Fin n => k < i ∧ x k = true)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hk : k = j
      · subst hk; simp [flip_apply_self, hx, h]
      · simp [flip_apply_ne _ hk, hk]
    rw [hset, Finset.card_insert_of_notMem (by simp [hx]), pow_succ]
    ring
  · have hset : (Finset.univ.filter (fun k : Fin n => k < i ∧ x k = true)) =
        insert j (Finset.univ.filter (fun k : Fin n => k < i ∧ flip x j k = true)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hk : k = j
      · subst hk; simp [hx, h]
      · simp [flip_apply_ne _ hk, hk]
    rw [hset, Finset.card_insert_of_notMem (by simp [flip_apply_self, hx]), pow_succ]
    ring

theorem eta_mul_self (i : Fin n) (x : Bits n) : eta i x * eta i x = 1 := by
  unfold eta
  rw [← pow_add, ← two_mul, pow_mul]; simp

theorem star_eta (i : Fin n) (x : Bits n) : star (eta i x) = eta i x := by
  unfold eta; simp

theorem T_mul_T_apply (i j : Fin n) (y x : Bits n) :
    (T i * T j) y x = if y = flip (flip x j) i then eta i (flip x j) * eta j x else 0 := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (flip x j)]
  · simp [T]
  · intro z _ hz; simp [T, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem T_isHermitian (i : Fin n) : (T i).IsHermitian := by
  refine Matrix.IsHermitian.ext fun y x => ?_
  show star (if x = flip y i then eta i y else 0) = if y = flip x i then eta i x else 0
  by_cases h : y = flip x i
  · have h' : x = flip y i := (eq_flip_iff x y i).mp h
    rw [if_pos h, if_pos h', star_eta, h, eta_flip_of_le i i x le_rfl]
  · have h' : ¬ x = flip y i := fun h' => h ((eq_flip_iff x y i).mpr h')
    rw [if_neg h, if_neg h']; simp

theorem clifford (i j : Fin n) :
    T i * T j + T j * T i = if i = j then (2 : ℂ) • (1 : Matrix (Bits n) (Bits n) ℂ) else 0 := by
  ext y x
  rw [Matrix.add_apply, T_mul_T_apply, T_mul_T_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, flip_flip, eta_flip_of_le i i x le_rfl, eta_mul_self]
    by_cases hyx : y = x
    · subst hyx; simp; norm_num
    · simp [hyx, Matrix.one_apply_ne hyx]
  · rw [if_neg hij, flip_comm x i j, Matrix.zero_apply]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [eta_flip_of_le i j x h.le, eta_flip_of_lt j i x h]
      split_ifs <;> ring
    · rw [eta_flip_of_lt i j x h, eta_flip_of_le j i x h.le]
      split_ifs <;> ring

end SuzukiAux

open Suzuki2026

theorem solution {n : ℕ} (i j : Fin n) :
    (T i).IsHermitian ∧ T i * T j + T j * T i = if i = j then (2 : ℂ) • 1 else 0 :=
  ⟨SuzukiAux.T_isHermitian i, SuzukiAux.clifford i j⟩
