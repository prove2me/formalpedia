-- Prove2me | solution 1 for YMStringTension.rrColor_matching_injective
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:51:12.155736+00:00
-- url     : https://prove2.me/submissions/77125600-ec5f-46b5-b65e-b2c0c06b596b

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R
import Theorems.hex_60.hex_67.Thm_YMStringTension_mod_sum_lt
import Theorems.hex_6f.hex_09.Thm_YMStringTension_rrColor_doubles

open YMStringTension

theorem solution (d a b1 b2 : Nat) (hd : d >= 2)
    (ha : a < 2 * d - 1) (hb1 : b1 < 2 * d - 1) (hb2 : b2 < 2 * d - 1)
    (heq : (d * (a + b1)) % (2 * d - 1) = (d * (a + b2)) % (2 * d - 1)) :
    b1 = b2 := by
  have h1 := rrColor_doubles d a b1 hd
  have h2 := rrColor_doubles d a b2 hd
  rw [heq] at h1
  have hmod : (a + b1) % (2 * d - 1) = (a + b2) % (2 * d - 1) := h1.symm.trans h2
  rw [mod_sum_lt (2 * d - 1) a b1 ha hb1, mod_sum_lt (2 * d - 1) a b2 ha hb2] at hmod
  by_cases hlt1 : a + b1 < 2 * d - 1 <;> by_cases hlt2 : a + b2 < 2 * d - 1 <;> simp [hlt1, hlt2] at hmod <;> omega
