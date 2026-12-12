-- Prove2me | solution 1 for EdgeReconV2.padicVal_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:26:56.794616+00:00
-- url     : https://prove2.me/submissions/0c942253-27c6-42f3-a97f-8990e0a68e12

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem solution (p : Nat) (hp : 2 ≤ p) :
    ∀ (bound m : Nat), m ≤ bound → 0 < m →
      p ^ (padicVal p hp m) ∣ m ∧ ¬ (p ^ (padicVal p hp m + 1) ∣ m)
  | 0, m, hle, hm => by omega
  | bound + 1, m, hle, hm => by
    unfold padicVal
    have hm0 : m ≠ 0 := by omega
    simp only [hm0, ↓reduceDIte]
    by_cases hd : m % p = 0
    · simp only [hd, ↓reduceDIte]
      have hlt : m / p < m := Nat.div_lt_self hm (by omega)
      have hdiv_pos : 0 < m / p := by
        have hdm := Nat.div_add_mod m p
        cases hq : m / p with
        | zero => rw [hq, Nat.mul_zero, hd, Nat.add_zero] at hdm; omega
        | succ _ => exact Nat.succ_pos _
      have ⟨hd1, hd2⟩ := solution p hp bound (m / p) (by omega) hdiv_pos
      have hm_eq : m = p * (m / p) := by
        have hdm := Nat.div_add_mod m p; omega
      let v := padicVal p hp (m / p)
      constructor
      · rcases hd1 with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        calc m = p * (m / p) := hm_eq
          _ = p * (p ^ v * q) := by rw [hq]
          _ = p ^ v * p * q := by rw [← Nat.mul_assoc, Nat.mul_comm p (p ^ v)]
          _ = p ^ (1 + v) * q := by rw [Nat.add_comm 1 v, Nat.pow_succ]
      · intro ⟨q, hq⟩
        apply hd2
        refine ⟨q, ?_⟩
        have h1 : p * (m / p) = p * (p ^ (v + 1) * q) := by
          calc p * (m / p) = m := hm_eq.symm
            _ = p ^ (1 + v + 1) * q := hq
            _ = p ^ (v + 1) * p * q := by rw [Nat.add_comm 1 v, Nat.pow_succ]
            _ = p * (p ^ (v + 1) * q) := by rw [Nat.mul_comm (p ^ (v + 1)) p, Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) h1
    · simp only [hd, ↓reduceDIte, Nat.pow_zero, Nat.zero_add, Nat.pow_one]
      refine ⟨Nat.one_dvd m, fun h => hd (Nat.mod_eq_zero_of_dvd h)⟩
