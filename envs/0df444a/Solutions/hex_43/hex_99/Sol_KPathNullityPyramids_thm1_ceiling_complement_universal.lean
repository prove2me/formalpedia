-- Prove2me | solution 1 for KPathNullityPyramids.thm1_ceiling_complement_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:11:16.749384+00:00
-- url     : https://prove2.me/submissions/0faa2fd5-accb-4401-9e8c-b2b719e533b1

import Definitions.hex_7c.hex_46.Def_KPathNullityPyramidsCore_82W8A1

open KPathNullityPyramids

theorem solution (k A B Q : Nat) (hk : k ≥ 1) (hsum : A + B = k * Q + 1) :
    (A + k - 1) / k + (B + k - 1) / k = Q + 1 := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.add_sub_cancel, Nat.div_one, Nat.one_mul] at hsum ⊢
    exact hsum
  have hkpos : 0 < k := by omega
  let qA := A / k
  let rA := A % k
  have hA : k * qA + rA = A := Nat.div_add_mod A k
  have hrA : rA < k := Nat.mod_lt A hkpos
  have hAq : (A + k - 1) / k = if rA = 0 then qA else qA + 1 := by
    match hr0 : rA with
    | 0 =>
      simp only [↓reduceIte]
      have h1 : A + k - 1 = (k - 1) + k * qA := by omega
      rw [h1, Nat.add_mul_div_left _ _ hkpos, Nat.div_eq_of_lt (by omega : k - 1 < k), Nat.zero_add]
    | r' + 1 =>
      have hne : ¬ (r' + 1 = 0) := by omega
      simp only [hne, ↓reduceIte]
      have h1 : A + k - 1 = r' + k * (qA + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [h1, Nat.add_mul_div_left _ _ hkpos, Nat.div_eq_of_lt (by omega : r' < k), Nat.zero_add]
  rw [hAq]
  match hr0 : rA with
  | 0 =>
    simp only [↓reduceIte]
    have hqle : qA ≤ Q := by
      rcases Nat.lt_or_ge Q qA with hlt | hge
      · have hstep : k * (Q + 1) ≤ k * qA := Nat.mul_le_mul_left k hlt
        rw [Nat.mul_add, Nat.mul_one] at hstep
        omega
      · exact hge
    have hB : B + k - 1 = 0 + k * (Q - qA + 1) := by
      rw [Nat.zero_add, Nat.mul_add, Nat.mul_one, Nat.mul_sub_left_distrib]
      have : k * qA ≤ k * Q := Nat.mul_le_mul_left k hqle
      omega
    rw [hB, Nat.add_mul_div_left _ _ hkpos, Nat.zero_div, Nat.zero_add]
    omega
  | 1 =>
    have hne : ¬ (1 = 0) := by decide
    simp only [hne, ↓reduceIte]
    have hqle : qA ≤ Q := by
      rcases Nat.lt_or_ge Q qA with hlt | hge
      · have hstep : k * (Q + 1) ≤ k * qA := Nat.mul_le_mul_left k hlt
        rw [Nat.mul_add, Nat.mul_one] at hstep
        omega
      · exact hge
    have hB : B + k - 1 = (k - 1) + k * (Q - qA) := by
      rw [Nat.mul_sub_left_distrib]
      have : k * qA ≤ k * Q := Nat.mul_le_mul_left k hqle
      omega
    rw [hB, Nat.add_mul_div_left _ _ hkpos, Nat.div_eq_of_lt (by omega : k - 1 < k), Nat.zero_add]
    omega
  | r' + 2 =>
    have hne : ¬ (r' + 2 = 0) := by omega
    simp only [hne, ↓reduceIte]
    have hqlt : qA + 1 ≤ Q := by
      rcases Nat.lt_or_ge Q (qA + 1) with hlt | hge
      · have hstep : k * Q ≤ k * qA := Nat.mul_le_mul_left k (by omega)
        omega
      · exact hge
    have hB : B + k - 1 = (k - 2 - r') + k * (Q - qA) := by
      rw [Nat.mul_sub_left_distrib]
      have hle : k * (qA + 1) ≤ k * Q := Nat.mul_le_mul_left k hqlt
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    rw [hB, Nat.add_mul_div_left _ _ hkpos, Nat.div_eq_of_lt (by omega : k - 2 - r' < k), Nat.zero_add]
    omega
