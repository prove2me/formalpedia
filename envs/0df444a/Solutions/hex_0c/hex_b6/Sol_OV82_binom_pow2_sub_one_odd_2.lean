-- Prove2me | solution 2 for OV82.binom_pow2_sub_one_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:44:05.734083+00:00
-- url     : https://prove2.me/submissions/9ebb291b-47bf-4fee-bcb1-debcf501dc37

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_d0.hex_10.Thm_OV82_binom_gt_zero
import Theorems.hex_31.hex_ea.Thm_OV82_binom_self
import Theorems.hex_68.hex_a4.Thm_OV82_binom_vandermonde
import Theorems.hex_f9.hex_1c.Thm_OV82_sumRangeNat_single_mod2

open OV82

theorem solution (a : Nat) :
    ∀ k, k ≤ 2 ^ a - 1 → binom (2 ^ a - 1) k % 2 = 1 := by
  induction a with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ a ih =>
    have hpow_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
    have hpow_succ : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by
      rw [Nat.pow_succ]; omega
    have heven : ∀ j, 1 ≤ j → j < 2 ^ a → binom (2 ^ a) j % 2 = 0 := by
      intro j hj1 hj2
      cases j with
      | zero => omega
      | succ j' =>
        have hsub : 2 ^ a = (2 ^ a - 1) + 1 := by omega
        rw [hsub]
        change (binom (2 ^ a - 1) j' + binom (2 ^ a - 1) (j' + 1)) % 2 = 0
        have h1 := ih j' (by omega)
        have h2 := ih (j' + 1) (by omega)
        omega
    intro k hk
    have hsplit : 2 ^ (a + 1) - 1 = 2 ^ a + (2 ^ a - 1) := by omega
    rw [hsplit, binom_vandermonde (2 ^ a) (2 ^ a - 1) k]
    by_cases hlt : k < 2 ^ a
    · rw [sumRangeNat_single_mod2 _ k 0 (Nat.zero_le k)]
      · simp only [binom, Nat.sub_zero, Nat.one_mul]
        exact ih k (by omega)
      · intro j hj hne
        have hj1 : 1 ≤ j := by omega
        have hj2 : j < 2 ^ a := by omega
        have hj_ev := heven j hj1 hj2
        have hmul : (binom (2 ^ a) j * binom (2 ^ a - 1) (k - j)) % 2 =
            ((binom (2 ^ a) j % 2) * (binom (2 ^ a - 1) (k - j) % 2)) % 2 := Nat.mul_mod _ _ 2
        rw [hmul, hj_ev]; simp
    · rw [sumRangeNat_single_mod2 _ k (2 ^ a) (by omega)]
      · rw [binom_self, Nat.one_mul]
        exact ih (k - 2 ^ a) (by omega)
      · intro j hj hne
        by_cases hj0 : j = 0
        · subst hj0
          rw [Nat.sub_zero, binom_gt_zero (2 ^ a - 1) k (by omega), Nat.mul_zero]
        · by_cases hjlt : j < 2 ^ a
          · have hj_ev := heven j (by omega) hjlt
            have hmul : (binom (2 ^ a) j * binom (2 ^ a - 1) (k - j)) % 2 =
                ((binom (2 ^ a) j % 2) * (binom (2 ^ a - 1) (k - j) % 2)) % 2 := Nat.mul_mod _ _ 2
            rw [hmul, hj_ev]; simp
          · have hjgt : 2 ^ a < j := by omega
            rw [binom_gt_zero (2 ^ a) j hjgt, Nat.zero_mul]
