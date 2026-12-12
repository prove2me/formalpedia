-- Prove2me | solution 1 for WalshScramble.walsh_asymptotic_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:41:27.943578+00:00
-- url     : https://prove2.me/submissions/589fb059-7e3f-45ad-beb9-074c82ee2c27

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_f6.hex_fa.Thm_WalshScramble_central_binom_lower_bound
import Theorems.hex_7b.hex_d4.Thm_WalshScramble_central_binom_sharp_bound

open WalshScramble

theorem solution (C : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → C * (k * binom (2 ^ k) (2 ^ (k - 1))) < 2 ^ (2 ^ k - 1) := by
  refine ⟨4 * C * C + 12, fun k hk => ?_⟩
  let m := 2 ^ (k - 1)
  have h2m : 2 * m = 2 ^ k := by
    have hke : k = (k - 1) + 1 := by omega
    calc 2 * m = 2 ^ (k - 1) * 2 := Nat.mul_comm 2 m
      _ = 2 ^ ((k - 1) + 1) := (Nat.pow_succ 2 (k - 1)).symm
      _ = 2 ^ k := by rw [← hke]
  have hcb := central_binom_sharp_bound m
  have hposC : 0 < binom (2 * m) m := by
    have hlow := central_binom_lower_bound m (Nat.two_pow_pos (k - 1))
    have h2pos : 0 < 2 ^ (2 * m) := Nat.two_pow_pos (2 * m)
    cases hc : binom (2 * m) m with
    | zero => rw [hc, Nat.mul_zero] at hlow; omega
    | succ _ => exact Nat.succ_pos _
  have hcube : ∀ r : Nat, 11 ≤ r → (r + 1) * (r + 1) * (r + 1) < 3 * 2 ^ r + 1 := by
    intro r hr
    induction r with
    | zero => omega
    | succ t ih =>
      by_cases ht : t < 11
      · have : t = 10 := by omega
        subst this; decide
      · have hih := ih (by omega)
        rw [Nat.pow_succ]
        have hstep : (t + 1 + 1) * (t + 1 + 1) * (t + 1 + 1) ≤ 2 * ((t + 1) * (t + 1) * (t + 1)) := by
          let u := t + 1
          have hu : 12 ≤ u := by omega
          have h1 : (u + 1) * (u + 1) = u * u + 2 * u + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
          have h2 : (u * u + 2 * u + 1) * (u + 1) = u * u * u + 3 * (u * u) + 3 * u + 1 := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.one_mul]
            have : 2 * u * u = 2 * (u * u) := Nat.mul_assoc 2 u u
            omega
          have h3 : 3 * (u * u) + 3 * u + 1 ≤ u * u * u := by
            have ha : 12 * (u * u) ≤ u * (u * u) := Nat.mul_le_mul_right (u * u) hu
            have hb : u * (u * u) = u * u * u := (Nat.mul_assoc u u u).symm
            have hc : 12 * u ≤ u * u := Nat.mul_le_mul_right u hu
            omega
          have hfinal : (u + 1) * (u + 1) * (u + 1) ≤ 2 * (u * u * u) := by
            rw [h1, h2]
            omega
          exact hfinal
        omega
  have hdom : 4 * (C * C) * (k * k) < 3 * m + 1 := by
    have h4c : 4 * (C * C) ≤ k := by
      have : 4 * C * C = 4 * (C * C) := Nat.mul_assoc 4 C C
      omega
    have hle : 4 * (C * C) * (k * k) ≤ k * k * k := by
      have h1 : 4 * (C * C) * (k * k) ≤ k * (k * k) := Nat.mul_le_mul_right (k * k) h4c
      rw [Nat.mul_assoc k k k]
      exact h1
    have hlt := hcube (k - 1) (by omega)
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1] at hlt
    exact Nat.lt_of_le_of_lt hle hlt
  have hsq_lt : (C * (k * binom (2 * m) m)) * (C * (k * binom (2 * m) m)) <
                2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1) := by
    have h4eq : 4 * (2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1)) = 4 ^ (2 * m) := by
      have hge1 : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      have hsum : (2 ^ k - 1) + (2 ^ k - 1) + 2 = 2 * (2 * m) := by omega
      have h4 : 4 ^ (2 * m) = 2 ^ (2 * (2 * m)) := by
        have : (4 : Nat) = 2 ^ 2 := rfl
        rw [this, ← Nat.pow_mul]
      rw [h4, ← hsum, Nat.pow_add, Nat.pow_add]
      have : 2 ^ 2 = 4 := rfl
      rw [this, Nat.mul_comm _ 4]
    have hmul : 4 * ((C * (k * binom (2 * m) m)) * (C * (k * binom (2 * m) m))) <
                4 * (2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1)) := by
      rw [h4eq]
      have hre : 4 * ((C * (k * binom (2 * m) m)) * (C * (k * binom (2 * m) m))) =
                 (binom (2 * m) m * binom (2 * m) m) * (4 * (C * C) * (k * k)) := by
        let B := binom (2 * m) m
        calc 4 * ((C * (k * B)) * (C * (k * B)))
            = 4 * ((C * C) * ((k * B) * (k * B))) := by
              congr 1
              calc (C * (k * B)) * (C * (k * B))
                  = C * ((k * B) * (C * (k * B))) := Nat.mul_assoc _ _ _
                _ = C * (C * ((k * B) * (k * B))) := by rw [Nat.mul_left_comm (k * B) C (k * B)]
                _ = (C * C) * ((k * B) * (k * B)) := (Nat.mul_assoc _ _ _).symm
          _ = 4 * ((C * C) * ((k * k) * (B * B))) := by
              congr 2
              calc (k * B) * (k * B) = k * (B * (k * B)) := Nat.mul_assoc _ _ _
                _ = k * (k * (B * B)) := by rw [Nat.mul_left_comm B k B]
                _ = (k * k) * (B * B) := (Nat.mul_assoc _ _ _).symm
          _ = (4 * (C * C) * (k * k)) * (B * B) := by
              rw [← Nat.mul_assoc 4 (C * C), ← Nat.mul_assoc (4 * (C * C)) (k * k)]
          _ = (B * B) * (4 * (C * C) * (k * k)) := Nat.mul_comm _ _
      rw [hre]
      have hpos2 : 0 < binom (2 * m) m * binom (2 * m) m := Nat.mul_pos hposC hposC
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hdom hpos2) hcb
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hlt_m : C * (k * binom (2 * m) m) < 2 ^ (2 ^ k - 1) := by
    rcases Nat.lt_or_ge (C * (k * binom (2 * m) m)) (2 ^ (2 ^ k - 1)) with hlt | hge
    · exact hlt
    · have hge2 : 2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1) ≤
          (C * (k * binom (2 * m) m)) * (C * (k * binom (2 * m) m)) := Nat.mul_le_mul hge hge
      omega
  rwa [h2m] at hlt_m
