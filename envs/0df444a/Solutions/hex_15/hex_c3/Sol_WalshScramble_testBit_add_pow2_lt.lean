-- Prove2me | solution 1 for WalshScramble.testBit_add_pow2_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:35:19.149023+00:00
-- url     : https://prove2.me/submissions/5836e0d1-becf-4d8c-9926-8f2809dadb23

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_64.hex_fc.Thm_WalshScramble_testBit_eq_mod2

open WalshScramble

theorem solution (a b j : Nat) (hj : j < b) :
    Nat.testBit (a + 2 ^ b) j = Nat.testBit a j := by
  rw [testBit_eq_mod2, testBit_eq_mod2]
  have hdiv : (a + 2 ^ b) / 2 ^ j = a / 2 ^ j + 2 ^ (b - j) := by
    have hpow : 2 ^ b = 2 ^ (b - j) * 2 ^ j := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hj)]
    rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
  have hev : 2 ^ (b - j) % 2 = 0 := by
    obtain ⟨t, ht⟩ : ∃ t, b - j = t + 1 := ⟨b - j - 1, by omega⟩
    rw [ht, Nat.pow_succ]
    omega
  rw [hdiv]
  have hmod : (a / 2 ^ j + 2 ^ (b - j)) % 2 = (a / 2 ^ j) % 2 := by omega
  rw [hmod]
