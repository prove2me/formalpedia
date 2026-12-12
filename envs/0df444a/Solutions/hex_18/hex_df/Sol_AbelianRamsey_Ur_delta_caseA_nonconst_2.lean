-- Prove2me | solution 2 for AbelianRamsey.Ur_delta_caseA_nonconst
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:27:56.748222+00:00
-- url     : https://prove2.me/submissions/f5104a41-80e2-470e-a517-b56abf6e6547

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (r c : Nat) (hr : 4 ≤ r) (hc : c ≤ r - 2) :
    let P := (r - 1) * (r + 1)
    let t' := if c = 0 then r - 1 else c * r + (r - 1)
    t' < P ∧ t' % (r - 1) = c ∧
    (r - 1) * UrS r c + t' ≠ (r - 1) * UrS r t' + c := by
  dsimp only
  have h1 : 3 ≤ r - 1 := by omega
  have h2 : 5 ≤ r + 1 := by omega
  have hP_ge : 15 ≤ (r - 1) * (r + 1) := Nat.mul_le_mul h1 h2
  by_cases hc0 : c = 0
  · subst hc0
    simp only [ite_true]
    have hlt1 : r - 1 < (r - 1) * (r + 1) := by
      have : (r - 1) * 2 ≤ (r - 1) * (r + 1) := Nat.mul_le_mul_left (r - 1) (by omega)
      omega
    have hlt2 : r - 1 < (r - 1) * r := by
      have : (r - 1) * 2 ≤ (r - 1) * r := Nat.mul_le_mul_left (r - 1) (by omega)
      omega
    have hUr0 : UrS r 0 = 0 := by
      unfold UrS
      have h0tail : 0 < (r - 1) * r := by omega
      simp [Nat.zero_div, Nat.zero_mod, h0tail]
    have hUrr : UrS r (r - 1) = 0 := by
      unfold UrS
      rw [Nat.div_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt1]
      simp [hlt2, Nat.div_eq_of_lt (show r - 1 < r by omega)]
    refine ⟨hlt1, Nat.mod_self (r - 1), ?_⟩
    rw [hUr0, hUrr]; omega
  · simp only [hc0, ite_false]
    have hlt2 : c * r + (r - 1) < (r - 1) * r := by
      have h1 : (c + 1) * r ≤ (r - 1) * r := Nat.mul_le_mul_right r (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hlt1 : c * r + (r - 1) < (r - 1) * (r + 1) := by
      have : (r - 1) * r ≤ (r - 1) * (r + 1) := Nat.mul_le_mul_left (r - 1) (by omega)
      omega
    have hc_lttail : c < (r - 1) * r := by
      have : (r - 1) * 1 ≤ (r - 1) * r := Nat.mul_le_mul_left (r - 1) (by omega)
      omega
    have hc_ltP : c < (r - 1) * (r + 1) := by
      have : (r - 1) * r ≤ (r - 1) * (r + 1) := Nat.mul_le_mul_left (r - 1) (by omega)
      omega
    have hUrc : UrS r c = 0 := by
      unfold UrS
      rw [Nat.div_eq_of_lt hc_ltP, Nat.mod_eq_of_lt hc_ltP]
      simp [hc_lttail, Nat.div_eq_of_lt (show c < r by omega)]
    have hUrt : UrS r (c * r + (r - 1)) = c := by
      unfold UrS
      rw [Nat.div_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt1]
      have hdiv : (c * r + (r - 1)) / r = c := by
        rw [Nat.mul_comm c r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      simp [hlt2, hdiv]
    have hmod : (c * r + (r - 1)) % (r - 1) = c := by
      have hrew : c * r + (r - 1) = (c + 1) * (r - 1) + c := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one]
        have : c ≤ c * r := Nat.le_mul_of_pos_right c (by omega)
        omega
      rw [hrew, Nat.mul_add_mod_of_lt (by omega)]
    refine ⟨hlt1, hmod, ?_⟩
    rw [hUrc, hUrt]
    have hmul : (r - 1) * c + c = c * r := by
      rw [Nat.mul_comm (r - 1) c, Nat.mul_sub_left_distrib, Nat.mul_one]
      have : c ≤ c * r := Nat.le_mul_of_pos_right c (by omega)
      omega
    omega
