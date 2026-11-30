-- Prove2me | Definitions.hex_b6.hex_c8.Def_Polychromatic418967fa_Branch219_Segment000
-- name    : Polychromatic418967fa_Branch219_Segment000
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:33:16.951401+00:00
-- url     : https://prove2.me/theorems/b6c80c7c-c75d-4c7a-be2e-1f3e9be36593
-- title:
--   Polychromatic branch proof segment
-- statement:
--   Checked segment of the pinned Polychromatic branch proof. Kernel types, definition values and allowed axioms match the original proof.
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/FourThree/Compute.lean

import Definitions.hex_c1.hex_a3.Def_Polychromatic418967fa_Helpers016
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.defProp false

def Polychromatic418967fa.branch_219_segment_000 : allB 100 219 :=
  allB_succ 99 219 (allA_succ_of_accept 98 99 219 (Polychromatic418967fa.accept_18_8_9_3_1_2645 98 99 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 99 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 97 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 99 219 3 32 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 95 99 219 (Polychromatic418967fa.accept_13_4_8_11_1_1937 95 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 99 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 94 99 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 99 219 3 31 33 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 99 219
  (Polychromatic418967fa.accept_13_1_8_11_1_724 92 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 99 219 (Polychromatic418967fa.accept_17_6_14_15_1_5505 91 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 99 219 3 30 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 99 219 (Polychromatic418967fa.accept_19_13_4_10_1_7452
  89 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 99 219
  (Polychromatic418967fa.accept_13_10_8_11_1_1985 88 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 99 219 3 29 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 86 99 219 (Polychromatic418967fa.accept_16_6_3_11_1_3751 86 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 99 219 (Polychromatic418967fa.accept_18_13_9_3_1_5114 85 99
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 99 219 3 28 33 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 99 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 83 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 99 219 (Polychromatic418967fa.accept_13_4_8_11_1_1937 82 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 99 219 3 27 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 99 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 80
  99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 99 219
  (Polychromatic418967fa.accept_13_1_8_11_1_724 79 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 99 219 3 26 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 77 99 219 (Polychromatic418967fa.accept_19_1_4_10_1_12988 77 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 99 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 76 99 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 99 219 3 25 33 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 99 219
  (Polychromatic418967fa.accept_13_9_8_11_1_725 74 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 99 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 73 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 99 219 3 24 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 99 219 (Polychromatic418967fa.accept_13_6_8_11_1_5398
  71 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 99 219
  (Polychromatic418967fa.accept_16_6_3_11_1_3751 70 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 99 219 3 23 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 68 99 219 (Polychromatic418967fa.accept_13_3_8_11_1_1906 68 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 99 219 (Polychromatic418967fa.accept_17_16_14_15_1_1250 67 99
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 99 219 3 22 33 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 99 219
  (Polychromatic418967fa.accept_19_8_4_10_1_7393 65 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 99 219 (Polychromatic418967fa.accept_14_8_1_9_1_2085 64 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 99 219 3 21 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 99 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 62
  99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 99 219
  (Polychromatic418967fa.accept_13_9_8_11_1_725 61 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 99 219 3 20 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 99 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 59 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 99 219 (Polychromatic418967fa.accept_13_6_8_11_1_5398 58 99
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 99 219 3 19 33 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 99 219
  (Polychromatic418967fa.accept_13_4_8_11_1_1937 56 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 99 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 55 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 99 219 3 18 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 99 219 (Polychromatic418967fa.accept_13_1_8_11_1_724
  53 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 99 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 52 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 99 219 3 17 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 99 219 (Polychromatic418967fa.accept_14_8_1_9_1_2085 50 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 99 219 (Polychromatic418967fa.accept_13_10_8_11_1_1985 49 99
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 99 219 3 16 33 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 99 219
  (Polychromatic418967fa.accept_16_15_3_11_1_5997 47 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 99 219 (Polychromatic418967fa.accept_16_14_3_11_1_5969 46 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 99 219 3 15 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 99 219 (Polychromatic418967fa.accept_18_8_9_3_1_2645
  44 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 99 219
  (Polychromatic418967fa.accept_13_4_8_11_1_1937 43 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 99 219 3 14 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 99 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 41 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 99 219 (Polychromatic418967fa.accept_13_1_8_11_1_724 40 99 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 99 219 3 13 33 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 99 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 38 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 99 219 (Polychromatic418967fa.accept_17_3_14_15_1_5502 37 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 99 219 3 12 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 99 219 (Polychromatic418967fa.accept_13_9_8_11_1_725
  35 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 99 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 34 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 99 219 3 11 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 99 219 (Polychromatic418967fa.accept_13_6_8_11_1_5398 32 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 99 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 31 99 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 99 219 3 10 33 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 99 219
  (Polychromatic418967fa.accept_13_3_8_11_1_1906 29 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 99 219 (Polychromatic418967fa.accept_19_9_4_10_1_7370 28 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 99 219 3 9 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 99 219 (Polychromatic418967fa.accept_18_8_9_3_1_2645 26 99 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 99 219
  (Polychromatic418967fa.accept_18_7_9_3_1_800 25 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 99 219 3 8 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 99 219 (Polychromatic418967fa.accept_13_10_8_11_1_1985 23 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 99 219 (Polychromatic418967fa.accept_13_9_8_11_1_725 22 99 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 99 219 3 7 33 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 99 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 20 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 99 219 (Polychromatic418967fa.accept_13_6_8_11_1_5398 19 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 99 219 3 6 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 99 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 17 99 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 99 219
  (Polychromatic418967fa.accept_13_3_8_11_1_1906 16 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 99 219 3 5 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 99 219 (Polychromatic418967fa.accept_13_1_8_11_1_724 14 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 99 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 13 99 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 99 219 3 4 33 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 99 219
  (Polychromatic418967fa.accept_21_11_15_9_1_3868 11 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 99 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 10 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 99 219 3 3 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 99 219 (Polychromatic418967fa.accept_14_8_1_9_1_2085 8 99 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 99 219
  (Polychromatic418967fa.accept_16_7_3_11_1_3682 7 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 99 219 3 2 33 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 99 219 (Polychromatic418967fa.accept_21_5_15_9_1_11534 5 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 99 219 (Polychromatic418967fa.accept_13_4_8_11_1_1937 4 99 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 99 219 3 1 33 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 99 219
  (Polychromatic418967fa.accept_18_2_9_3_1_3825 2 99 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 99 219 (Polychromatic418967fa.accept_13_1_8_11_1_724 1 99 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 99
  219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 98
  219 (allA_succ_of_accept 97 98 219 (accept_3_4 97 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 98 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 96 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 98 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 95 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 98 219 (accept_3_4 94 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 93 98 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 98 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 92 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 98 219 (accept_3_4 91 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90
  98 219 (Polychromatic418967fa.accept_12_6_2_3_1_354 90 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 89 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 98 219 (accept_3_4 88 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 98 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 87 98 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 98 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 86 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 98 219 (accept_3_4 85 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84
  98 219 (Polychromatic418967fa.accept_10_4_8_9_1_784 84 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 98 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 83 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 98 219 (accept_3_4 82 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 81 98 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 98 219
  (Polychromatic418967fa.accept_21_17_14_9_1_8456 80 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 98 219 (accept_3_4 79 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78
  98 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 78 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 77 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 98 219 (accept_3_4 76 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 98 219 (Polychromatic418967fa.accept_22_9_10_21_1_12997 75 98 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 98 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 74 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 98 219 (accept_3_4 73 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72
  98 219 (Polychromatic418967fa.accept_19_15_3_10_1_10389 72 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 98 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 98 219 (accept_3_4 70 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 98 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 98 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 68 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 98 219 (accept_3_4 67 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66
  98 219 (Polychromatic418967fa.accept_12_6_2_3_1_354 66 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 65 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 98 219 (accept_3_4 64 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 98 219 (Polychromatic418967fa.accept_15_3_8_9_1_795 63 98 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 98 219
  (Polychromatic418967fa.accept_15_2_8_9_1_4294 62 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 98 219 (accept_3_4 61 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60
  98 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 60 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 98 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 98 219 (accept_3_4 58 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 98 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 98 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 56 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 98 219 (accept_3_4 55 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  98 219 (Polychromatic418967fa.accept_10_4_8_9_1_784 54 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 98 219 (accept_3_4 52 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 98 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 51 98 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 98 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 50 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 98 219 (accept_3_4 49 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  98 219 (Polychromatic418967fa.accept_13_9_7_11_1_1292 48 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 98 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 98 219 (accept_3_4 46 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 98 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 98 219
  (Polychromatic418967fa.accept_10_4_8_9_1_784 44 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 98 219 (accept_3_4 43 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  98 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 42 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 98 219 (accept_3_4 40 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 98 219 (Polychromatic418967fa.accept_16_7_2_11_1_931 39 98 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 98 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 38 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 98 219 (accept_3_4 37 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  98 219 (Polychromatic418967fa.accept_17_2_13_15_1_4349 36 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 98 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 98 219 (accept_3_4 34 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 98 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 98 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 32 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 98 219 (accept_3_4 31 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  98 219 (Polychromatic418967fa.accept_12_6_2_3_1_354 30 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 98 219 (accept_3_4 28 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 98 219 (Polychromatic418967fa.accept_10_7_8_9_1_785 27 98 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 98 219
  (Polychromatic418967fa.accept_19_7_3_10_1_4674 26 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 98 219 (accept_3_4 25 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  98 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 24 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 98 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 98 219 (accept_3_4 22 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 98 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 98 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 20 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 98 219 (accept_3_4 19 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  98 219 (Polychromatic418967fa.accept_12_6_2_3_1_354 18 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 98 219 (accept_3_4 16 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 98 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 98 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 98 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 14 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 98 219 (accept_3_4 13 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  98 219 (Polychromatic418967fa.accept_13_12_7_11_1_1935 12 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 98 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 98 219 (accept_3_4 10 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 98 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 98 219
  (Polychromatic418967fa.accept_17_8_13_15_1_2143 8 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 98 219 (accept_3_4 7 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 98
  219 (Polychromatic418967fa.accept_9_6_8_3_1_183 6 98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 98 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 98 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 98 219 (accept_3_4 4 98 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 98 219 (Polychromatic418967fa.accept_13_3_7_11_1_1904 3 98 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 98 219 (Polychromatic418967fa.accept_9_2_8_3_1_181 2
  98 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 98 219 (accept_3_4 1 98 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 98
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 97
  219 (allA_succ_of_accept 96 97 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 96 97 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 97 219 (accept_3_5 95 97 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 94 97 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 94 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 97 219 (Polychromatic418967fa.accept_12_9_1_3_1_350
  93 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 97 219 (accept_3_5 92
  97 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 97 219
  (Polychromatic418967fa.accept_9_1_7_3_1_41 91 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 90 97 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 90 97 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 97 219 (accept_3_5 89 97 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 97 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 88 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 97 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 87
  97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 97 219 (accept_3_5 86 97
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 97 219 (Polychromatic418967fa.accept_7_1_6_2_1_18
  85 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 97 219
  (Polychromatic418967fa.accept_18_12_7_3_1_2666 84 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 97 219 (accept_3_5 83 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82
  97 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 82 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 97 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 81 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 97 219 (accept_3_5 80 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 97 219 (Polychromatic418967fa.accept_16_15_1_11_1_3747 79 97 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 97 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 78 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 97 219 (accept_3_5 77 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76
  97 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 97 219 (Polychromatic418967fa.accept_19_18_2_10_1_10412 75 97 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 97 219 (accept_3_5 74 97 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 97 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 73 97 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 97 219
  (Polychromatic418967fa.accept_10_2_7_9_1_783 72 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 97 219 (accept_3_5 71 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  97 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 97 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 69 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 97 219 (accept_3_5 68 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 97 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 67 97 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 97 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 66 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 97 219 (accept_3_5 65 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  97 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 97 219 (Polychromatic418967fa.accept_11_8_9_10_1_503 63 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 97 219 (accept_3_5 62 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 97 219 (Polychromatic418967fa.accept_15_1_7_9_1_20 61 97 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 97 219
  (Polychromatic418967fa.accept_7_4_6_2_1_451 60 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 97 219 (accept_3_5 59 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  97 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 97 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 57 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 97 219 (accept_3_5 56 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 97 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 55 97 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 97 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 54 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 97 219 (accept_3_5 53 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  97 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 97 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 51 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 97 219 (accept_3_5 50 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 97 219 (Polychromatic418967fa.accept_9_4_7_3_1_43 49 97 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 97 219
  (Polychromatic418967fa.accept_10_8_7_9_1_425 48 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 97 219 (accept_3_5 47 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  97 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 97 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 45 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 97 219 (accept_3_5 44 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 97 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 43 97 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 97 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 42 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 97 219 (accept_3_5 41 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  97 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 97 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 39 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 97 219 (accept_3_5 38 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 97 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 37 97 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 97 219
  (Polychromatic418967fa.accept_7_1_6_2_1_18 36 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 97 219 (accept_3_5 35 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  97 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 97 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 33 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 97 219 (accept_3_5 32 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 97 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 31 97 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 97 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 30 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 97 219 (accept_3_5 29 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  97 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 97 219 (Polychromatic418967fa.accept_18_9_7_3_1_3871 27 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 97 219 (accept_3_5 26 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 97 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 25 97 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 97 219
  (Polychromatic418967fa.accept_7_3_6_2_1_90 24 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 97 219 (accept_3_5 23 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  97 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 97 219 (Polychromatic418967fa.accept_12_9_1_3_1_350 21 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 97 219 (accept_3_5 20 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 97 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 19 97 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 97 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 18 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 97 219 (accept_3_5 17 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  97 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 97 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 15 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 97 219 (accept_3_5 14 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 97 219 (Polychromatic418967fa.accept_9_4_7_3_1_43 13 97 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 97 219
  (Polychromatic418967fa.accept_10_2_7_9_1_783 12 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 97 219 (accept_3_5 11 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  97 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 97 219 (Polychromatic418967fa.accept_12_9_1_3_1_350 9 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 97 219 (accept_3_5 8 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 97 219 (Polychromatic418967fa.accept_20_7_17_19_1_4229 7 97 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 97 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 97 219 (accept_3_5 5 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 97
  219 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 97 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 97 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 3 97 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 97 219 (accept_3_5 2 97 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 97 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 1 97 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 97
  219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 96 219
  (allA_succ_of_accept 95 96 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 95 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 96 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 94 96 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 96 219 3 31 32 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 96 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 92 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 96 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 91 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 96 219 3 30 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 96 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 89
  96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 96 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 88 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 96 219 3 29 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 86 96 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 86 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 96 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 85 96 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 96 219 3 28 32 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 96 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 83 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 96 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 82 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 96 219 3 27 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 96 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 80
  96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 96 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 79 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 96 219 3 26 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 77 96 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 77 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 96 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 76 96 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 96 219 3 25 32 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 96 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 74 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 96 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 73 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 96 219 3 24 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 96 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 71
  96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 96 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 70 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 96 219 3 23 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 68 96 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 68 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 96 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 67 96 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 96 219 3 22 32 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 96 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 65 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 96 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 64 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 96 219 3 21 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 96 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 62
  96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 96 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 61 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 96 219 3 20 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 96 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 59 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 96 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 58 96 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 96 219 3 19 32 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 96 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 56 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 96 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 55 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 96 219 3 18 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 96 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 53
  96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 96 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 52 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 96 219 3 17 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 96 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 50 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 96 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 49 96 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 96 219 3 16 32 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 96 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 47 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 96 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 46 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 96 219 3 15 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 96 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 44
  96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 96 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 43 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 96 219 3 14 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 96 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 41 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 96 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 40 96 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 96 219 3 13 32 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 96 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 38 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 96 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 37 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 96 219 3 12 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 96 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 35
  96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 96 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 34 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 96 219 3 11 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 96 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 32 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 96 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 31 96 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 96 219 3 10 32 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 96 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 29 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 96 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 28 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 96 219 3 9 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 96 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 26 96 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 96 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 25 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 96 219 3 8 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 96 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 23 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 96 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 22 96 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 96 219 3 7 32 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 96 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 20 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 96 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 19 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 96 219 3 6 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 96 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 17 96 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 96 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 16 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 96 219 3 5 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 96 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 14 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 96 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 13 96 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 96 219 3 4 32 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 96 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 11 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 96 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 10 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 96 219 3 3 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 96 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 8 96 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 96 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 7 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 96 219 3 2 32 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 96 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 5 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 96 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 4 96 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 96 219 3 1 32 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 96 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 2 96 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 96 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 1 96 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 96
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 95 219
  (allA_succ_of_accept 94 95 219 (accept_3_4 94 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93
  95 219 (Polychromatic418967fa.accept_12_9_11_3_1_772 93 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 92 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 95 219 (accept_3_4 91 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 95 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 90 95 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 95 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 89 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 95 219 (accept_3_4 88 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87
  95 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 87 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 86 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 95 219 (accept_3_4 85 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 95 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 84 95 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 95 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 83 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 95 219 (accept_3_4 82 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81
  95 219 (Polychromatic418967fa.accept_10_1_5_9_1_157 81 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 80 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 95 219 (accept_3_4 79 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 95 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 78 95 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 95 219
  (Polychromatic418967fa.accept_13_12_4_11_1_1925 77 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 95 219 (accept_3_4 76 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75
  95 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 75 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 74 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 95 219 (accept_3_4 73 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 95 219 (Polychromatic418967fa.accept_13_7_4_11_1_1967 72 95 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 95 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 71 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 95 219 (accept_3_4 70 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69
  95 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 69 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 95 219 (accept_3_4 67 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 95 219 (Polychromatic418967fa.accept_10_6_5_9_1_1233 66 95 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 95 219
  (Polychromatic418967fa.accept_9_2_5_3_1_37 65 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 95 219 (accept_3_4 64 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63
  95 219 (Polychromatic418967fa.accept_15_3_5_9_1_764 63 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 62 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 95 219 (accept_3_4 61 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 95 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 60 95 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 95 219
  (Polychromatic418967fa.accept_13_7_4_11_1_1967 59 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 95 219 (accept_3_4 58 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  95 219 (Polychromatic418967fa.accept_12_9_11_3_1_772 57 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 95 219 (accept_3_4 55 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 95 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 54 95 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 95 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 53 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 95 219 (accept_3_4 52 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  95 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 51 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 50 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 95 219 (accept_3_4 49 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 95 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 48 95 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 95 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 47 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 95 219 (accept_3_4 46 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  95 219 (Polychromatic418967fa.accept_12_9_11_3_1_772 45 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 95 219 (accept_3_4 43 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 95 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 42 95 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 95 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 41 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 95 219 (accept_3_4 40 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  95 219 (Polychromatic418967fa.accept_16_7_15_11_1_951 39 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 38 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 95 219 (accept_3_4 37 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 95 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 36 95 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 95 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 35 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 95 219 (accept_3_4 34 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  95 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 33 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 95 219 (accept_3_4 31 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 95 219 (Polychromatic418967fa.accept_14_2_11_9_1_2925 30 95 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 95 219
  (Polychromatic418967fa.accept_9_2_5_3_1_37 29 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 95 219 (accept_3_4 28 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  95 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 27 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 95 219 (accept_3_4 25 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 95 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 24 95 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 95 219
  (Polychromatic418967fa.accept_13_10_4_11_1_1969 23 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 95 219 (accept_3_4 22 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  95 219 (Polychromatic418967fa.accept_10_1_5_9_1_157 21 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 95 219 (accept_3_4 19 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 95 219 (Polychromatic418967fa.accept_15_3_5_9_1_764 18 95 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 95 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 17 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 95 219 (accept_3_4 16 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  95 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 15 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 95 219 (accept_3_4 13 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 95 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 12 95 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 95 219
  (Polychromatic418967fa.accept_9_2_5_3_1_37 11 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 95 219 (accept_3_4 10 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  95 219 (Polychromatic418967fa.accept_12_9_11_3_1_772 9 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 95 219 (accept_3_4 7 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 95 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 6 95 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 95 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 5 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 95 219 (accept_3_4 4 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 95
  219 (Polychromatic418967fa.accept_11_3_7_10_1_180 3 95 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 95 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 95 219 (accept_3_4 1 95 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 95
  219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 94 219
  (allA_succ_of_accept 93 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 93 94 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 94 219 (accept_3_5 92 94 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 91 94 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 91 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 94 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 90
  94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 94 219 (accept_3_5 89 94
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 94 219
  (Polychromatic418967fa.accept_9_7_4_3_1_204 88 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 87 94 219 (Polychromatic418967fa.accept_9_6_4_3_1_203 87 94 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 94 219 (accept_3_5 86 94 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 85 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 85 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 94 219
  (Polychromatic418967fa.accept_19_8_18_10_1_3360 84 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 94 219 (accept_3_5 83 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82
  94 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 82 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 81 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 94 219 (accept_3_5 80 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 94 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 79 94 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 94 219
  (Polychromatic418967fa.accept_7_1_3_2_1_13 78 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 94 219 (accept_3_5 77 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76
  94 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 76 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 94 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 75 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 94 219 (accept_3_5 74 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 94 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 94 219
  (Polychromatic418967fa.accept_13_7_3_11_1_280 72 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 94 219 (accept_3_5 71 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  94 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 70 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 94 219 (accept_3_5 68 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 94 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 94 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 94 219
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 66 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 94 219 (accept_3_5 65 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  94 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 64 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 94 219 (Polychromatic418967fa.accept_10_3_4_9_1_15 63 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 94 219 (accept_3_5 62 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 94 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 94 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 60 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 94 219 (accept_3_5 59 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  94 219 (Polychromatic418967fa.accept_10_8_4_9_1_1229 58 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 94 219 (accept_3_5 56 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 94 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 94 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 94 219
  (Polychromatic418967fa.accept_7_5_3_2_1_249 54 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 94 219 (accept_3_5 53 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  94 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 52 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 94 219 (Polychromatic418967fa.accept_9_6_4_3_1_203 51 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 94 219 (accept_3_5 50 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 94 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 94 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 48 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 94 219 (accept_3_5 47 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  94 219 (Polychromatic418967fa.accept_9_1_4_3_1_201 46 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 94 219 (accept_3_5 44 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 94 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 94 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 94 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 42 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 94 219 (accept_3_5 41 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  94 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 40 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 94 219 (Polychromatic418967fa.accept_21_18_10_9_1_5297 39 94 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 94 219 (accept_3_5 38 94 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 94 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 94 219
  (Polychromatic418967fa.accept_7_1_3_2_1_13 36 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 94 219 (accept_3_5 35 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  94 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 34 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 94 219 (accept_3_5 32 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 94 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 94 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 94 219
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 30 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 94 219 (accept_3_5 29 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  94 219 (Polychromatic418967fa.accept_9_1_4_3_1_201 28 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 94 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 27 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 94 219 (accept_3_5 26 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 94 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 94 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 24 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 94 219 (accept_3_5 23 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  94 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 22 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 94 219 (accept_3_5 20 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 94 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 94 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 94 219
  (Polychromatic418967fa.accept_10_8_4_9_1_1229 18 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 94 219 (accept_3_5 17 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  94 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 16 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 94 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 15 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 94 219 (accept_3_5 14 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 94 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 94 219
  (Polychromatic418967fa.accept_7_5_3_2_1_249 12 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 94 219 (accept_3_5 11 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  94 219 (Polychromatic418967fa.accept_9_1_4_3_1_201 10 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 94 219 (accept_3_5 8 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 94 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 94 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 94 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 6 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 94 219 (accept_3_5 5 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 94
  219 (Polychromatic418967fa.accept_20_4_14_19_1_4222 4 94 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 94 219 (Polychromatic418967fa.accept_10_3_4_9_1_15 3 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 94 219 (accept_3_5 2 94 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 94 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 94 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 94
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 93 219
  (allA_succ_of_accept 92 93 219 (Polychromatic418967fa.accept_11_4_5_10_1_926 92 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 93 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 91 93 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 93 219 3 30 31 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 93 219
  (Polychromatic418967fa.accept_12_5_9_3_1_85 89 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 93 219 (Polychromatic418967fa.accept_13_10_2_11_1_1920 88 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 93 219 3 29 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 93 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 86
  93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 93 219
  (Polychromatic418967fa.accept_12_1_9_3_1_370 85 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 93 219 3 28 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 83 93 219 (Polychromatic418967fa.accept_11_6_5_10_1_2724 83 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 93 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 82 93 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 93 219 3 27 31 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 93 219
  (Polychromatic418967fa.accept_15_5_3_9_1_283 80 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 93 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 79 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 93 219 3 26 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 93 219 (Polychromatic418967fa.accept_12_5_9_3_1_85 77
  93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 93 219
  (Polychromatic418967fa.accept_10_6_3_9_1_1207 76 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 93 219 3 25 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 74 93 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 74 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 93 219 (Polychromatic418967fa.accept_12_1_9_3_1_370 73 93 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 93 219 3 24 31 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 93 219
  (Polychromatic418967fa.accept_12_11_9_3_1_792 71 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 93 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 93 219 3 23 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 93 219 (Polychromatic418967fa.accept_13_3_2_11_1_1999
  68 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 93 219
  (Polychromatic418967fa.accept_12_7_9_3_1_767 67 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 93 219 3 22 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 65 93 219 (Polychromatic418967fa.accept_12_5_9_3_1_85 65 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 93 219 (Polychromatic418967fa.accept_10_4_3_9_1_1262 64 93 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 93 219 3 21 31 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 93 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 62 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 93 219 (Polychromatic418967fa.accept_11_6_5_10_1_2724 61 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 93 219 3 20 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 93 219 (Polychromatic418967fa.accept_11_4_5_10_1_926
  59 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 93 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 58 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 93 219 3 19 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 56 93 219 (Polychromatic418967fa.accept_10_6_3_9_1_1207 56 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 93 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 55 93 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 93 219 3 18 31 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 93 219
  (Polychromatic418967fa.accept_12_5_9_3_1_85 53 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 93 219 (Polychromatic418967fa.accept_20_12_13_19_1_8690 52 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 93 219 3 17 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 93 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 50
  93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 93 219
  (Polychromatic418967fa.accept_12_1_9_3_1_370 49 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 93 219 3 16 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 93 219 (Polychromatic418967fa.accept_12_11_9_3_1_792 47 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 93 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 93 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 93 219 3 15 31 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 93 219
  (Polychromatic418967fa.accept_10_4_3_9_1_1262 44 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 93 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 43 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 93 219 3 14 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 93 219 (Polychromatic418967fa.accept_12_5_9_3_1_85 41
  93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 93 219
  (Polychromatic418967fa.accept_15_10_3_9_1_3285 40 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 93 219 3 13 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 93 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 93 219 (Polychromatic418967fa.accept_11_4_5_10_1_926 37 93 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 93 219 3 12 31 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 93 219
  (Polychromatic418967fa.accept_12_11_9_3_1_792 35 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 93 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 93 219 3 11 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 93 219
  (Polychromatic418967fa.accept_20_12_13_19_1_8690 32 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 93 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 31 93 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 93 219 3 10 31 73 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 93 219
  (Polychromatic418967fa.accept_12_5_9_3_1_85 29 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 93 219 (Polychromatic418967fa.accept_11_6_5_10_1_2724 28 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 93 219 3 9 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 93 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 93 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 93 219
  (Polychromatic418967fa.accept_12_1_9_3_1_370 25 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 93 219 3 8 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 93 219 (Polychromatic418967fa.accept_12_11_9_3_1_792 23 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 93 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 93 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 93 219 3 7 31 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 93 219
  (Polychromatic418967fa.accept_15_5_3_9_1_283 20 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 93 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 19 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 93 219 3 6 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 93 219 (Polychromatic418967fa.accept_11_6_5_10_1_2724 17 93 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 93 219
  (Polychromatic418967fa.accept_10_6_3_9_1_1207 16 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 93 219 3 5 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 93 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 93 219 (Polychromatic418967fa.accept_12_1_9_3_1_370 13 93 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 93 219 3 4 31 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 93 219
  (Polychromatic418967fa.accept_12_11_9_3_1_792 11 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 93 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 93 219 3 3 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 93 219 (Polychromatic418967fa.accept_15_8_3_9_1_4220 8 93 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 93 219
  (Polychromatic418967fa.accept_12_7_9_3_1_767 7 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 93 219 3 2 31 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 93 219 (Polychromatic418967fa.accept_12_5_9_3_1_85 5 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 93 219 (Polychromatic418967fa.accept_10_4_3_9_1_1262 4 93 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 93 219 3 1 31 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 93 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 2 93 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 93 219 (Polychromatic418967fa.accept_12_1_9_3_1_370 1 93 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 93
  219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 92 219
  (allA_succ_of_accept 91 92 219 (accept_3_4 91 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90
  92 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 90 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 92 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 89 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 92 219 (accept_3_4 88 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 92 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 87 92 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 92 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 86 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 92 219 (accept_3_4 85 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84
  92 219 (Polychromatic418967fa.accept_16_4_12_11_1_2650 84 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 92 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 83 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 92 219 (accept_3_4 82 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 92 219 (Polychromatic418967fa.accept_10_1_2_9_1_152 81 92 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 92 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 80 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 92 219 (accept_3_4 79 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78
  92 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 78 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 92 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 77 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 92 219 (accept_3_4 76 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 92 219 (Polychromatic418967fa.accept_13_10_1_11_1_1961 75 92 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 92 219
  (Polychromatic418967fa.accept_13_9_1_11_1_275 74 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 92 219 (accept_3_4 73 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72
  92 219 (Polychromatic418967fa.accept_13_7_1_11_1_732 72 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 92 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 92 219 (accept_3_4 70 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 92 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 69 92 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 92 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 68 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 92 219 (accept_3_4 67 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66
  92 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 66 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 92 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 65 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 92 219 (accept_3_4 64 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 92 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 63 92 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 92 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 62 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 92 219 (accept_3_4 61 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60
  92 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 60 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 92 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 92 219 (accept_3_4 58 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 92 219 (Polychromatic418967fa.accept_10_7_2_9_1_775 57 92 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 92 219
  (Polychromatic418967fa.accept_15_11_2_9_1_1480 56 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 92 219 (accept_3_4 55 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  92 219 (Polychromatic418967fa.accept_12_6_8_3_1_82 54 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 92 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 92 219 (accept_3_4 52 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 92 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 51 92 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 92 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 50 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 92 219 (accept_3_4 49 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  92 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 48 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 92 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 92 219 (accept_3_4 46 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 92 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 45 92 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 92 219
  (Polychromatic418967fa.accept_9_8_2_3_1_447 44 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 92 219 (accept_3_4 43 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  92 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 42 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 92 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 92 219 (accept_3_4 40 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 92 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 39 92 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 92 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 38 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 92 219 (accept_3_4 37 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  92 219 (Polychromatic418967fa.accept_13_10_1_11_1_1961 36 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 92 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 92 219 (accept_3_4 34 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 92 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 33 92 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 92 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 32 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 92 219 (accept_3_4 31 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  92 219 (Polychromatic418967fa.accept_12_6_8_3_1_82 30 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 92 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 92 219 (accept_3_4 28 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 92 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 27 92 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 92 219
  (Polychromatic418967fa.accept_9_8_2_3_1_447 26 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 92 219 (accept_3_4 25 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  92 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 24 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 92 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 92 219 (accept_3_4 22 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 92 219 (Polychromatic418967fa.accept_10_1_2_9_1_152 21 92 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 92 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 20 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 92 219 (accept_3_4 19 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  92 219 (Polychromatic418967fa.accept_12_6_8_3_1_82 18 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 92 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 92 219 (accept_3_4 16 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 92 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 15 92 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 92 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 14 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 92 219 (accept_3_4 13 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  92 219 (Polychromatic418967fa.accept_13_12_1_11_1_1917 12 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 92 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 92 219 (accept_3_4 10 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 92 219 (Polychromatic418967fa.accept_13_9_1_11_1_275 9 92 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 92 219
  (Polychromatic418967fa.accept_9_8_2_3_1_447 8 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 92 219 (accept_3_4 7 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 92
  219 (Polychromatic418967fa.accept_7_6_1_2_1_230 6 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 92 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 92 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 92 219 (accept_3_4 4 92 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 92 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 3 92 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 92 219 (Polychromatic418967fa.accept_17_2_7_15_1_5525
  2 92 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 92 219 (accept_3_4 1 92
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 92
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 91 219
  (allA_succ_of_accept 90 91 219 (Polychromatic418967fa.accept_19_14_15_10_1_3359 90 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 91 219 (accept_3_5 89 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 91 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 88 91 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 91 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 87
  91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 91 219 (accept_3_5 86 91
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 91 219
  (Polychromatic418967fa.accept_9_4_1_3_1_190 85 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 91 219 (Polychromatic418967fa.accept_11_7_3_10_1_1461 84 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 91 219 (accept_3_5 83 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 91 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 82 91 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 91 219 (Polychromatic418967fa.accept_12_9_7_3_1_1309
  81 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 91 219 (accept_3_5 80
  91 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 91 219
  (Polychromatic418967fa.accept_9_7_1_3_1_443 79 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 91 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 78 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 91 219 (accept_3_5 77 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 91 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 91 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 91 219 (Polychromatic418967fa.accept_10_5_1_9_1_791
  75 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 91 219 (accept_3_5 74
  91 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 91 219
  (Polychromatic418967fa.accept_11_7_3_10_1_1461 73 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 91 219 (Polychromatic418967fa.accept_10_2_1_9_1_1248 72 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 91 219 (accept_3_5 71 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 91 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 70 91 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 91 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 69
  91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 91 219 (accept_3_5 68 91
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 91 219
  (Polychromatic418967fa.accept_9_4_1_3_1_190 67 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 91 219 (Polychromatic418967fa.accept_15_6_1_9_1_1476 66 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 91 219 (accept_3_5 65 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 91 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 91 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 91 219 (Polychromatic418967fa.accept_18_9_1_3_1_6451
  63 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 91 219 (accept_3_5 62
  91 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 91 219
  (Polychromatic418967fa.accept_9_7_1_3_1_443 61 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 91 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 60 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 91 219 (accept_3_5 59 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 91 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 58 91 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 91 219 (Polychromatic418967fa.accept_12_9_7_3_1_1309
  57 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 91 219 (accept_3_5 56
  91 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 91 219
  (Polychromatic418967fa.accept_10_5_1_9_1_791 55 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 91 219 (Polychromatic418967fa.accept_14_12_7_9_1_726 54 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 91 219 (accept_3_5 53 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 91 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 91 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 91 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 51
  91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 91 219 (accept_3_5 50 91
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 91 219
  (Polychromatic418967fa.accept_9_4_1_3_1_190 49 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 91 219 (Polychromatic418967fa.accept_10_8_1_9_1_413 48 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 91 219 (accept_3_5 47 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 91 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 91 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 91 219 (Polychromatic418967fa.accept_10_5_1_9_1_791
  45 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 91 219 (accept_3_5 44
  91 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 91 219
  (Polychromatic418967fa.accept_9_7_1_3_1_443 43 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 91 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 42 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 91 219 (accept_3_5 41 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 91 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 91 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 91 219 (Polychromatic418967fa.accept_21_18_7_9_1_2529
  39 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 91 219 (accept_3_5 38
  91 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 91 219
  (Polychromatic418967fa.accept_15_7_1_9_1_1500 37 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 91 219 (Polychromatic418967fa.accept_15_6_1_9_1_1476 36 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 91 219 (accept_3_5 35 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 91 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 91 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 91 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 33
  91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 91 219 (accept_3_5 32 91
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 91 219
  (Polychromatic418967fa.accept_9_4_1_3_1_190 31 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 91 219 (Polychromatic418967fa.accept_14_2_7_9_1_2937 30 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 91 219 (accept_3_5 29 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 91 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 91 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 91 219 (Polychromatic418967fa.accept_18_9_1_3_1_6451
  27 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 91 219 (accept_3_5 26
  91 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 91 219
  (Polychromatic418967fa.accept_9_7_1_3_1_443 25 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 91 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 24 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 91 219 (accept_3_5 23 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 91 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 91 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 91 219 (Polychromatic418967fa.accept_12_9_7_3_1_1309
  21 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 91 219 (accept_3_5 20
  91 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 91 219
  (Polychromatic418967fa.accept_14_5_7_9_1_3828 19 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 91 219 (Polychromatic418967fa.accept_10_8_1_9_1_413 18 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 91 219 (accept_3_5 17 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 91 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 91 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 91 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 15
  91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 91 219 (accept_3_5 14 91
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 91 219
  (Polychromatic418967fa.accept_9_4_1_3_1_190 13 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 91 219 (Polychromatic418967fa.accept_10_2_1_9_1_1248 12 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 91 219 (accept_3_5 11 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 91 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 91 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 91 219 (Polychromatic418967fa.accept_12_9_7_3_1_1309 9
  91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 91 219 (accept_3_5 8 91 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 91 219 (Polychromatic418967fa.accept_9_7_1_3_1_443 7
  91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 91 219
  (Polychromatic418967fa.accept_9_6_1_3_1_191 6 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 91 219 (accept_3_5 5 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 91
  219 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 91 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 91 219 (Polychromatic418967fa.accept_19_3_15_10_1_4688 3 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 91 219 (accept_3_5 2 91 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 91 219 (Polychromatic418967fa.accept_24_1_19_3_1_12972 1 91 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 91
  219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 90 219
  (allA_succ_of_accept 89 90 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 89 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 90 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 88 90 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 90 219 3 29 30 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 90 219
  (Polychromatic418967fa.accept_12_2_6_3_1_331 86 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 90 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 85 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 90 219 3 28 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 90 219 (Polychromatic418967fa.accept_19_7_14_10_1_6034
  83 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 90 219
  (Polychromatic418967fa.accept_12_10_6_3_1_786 82 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 90 219 3 27 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 80 90 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 80 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 90 219 (Polychromatic418967fa.accept_13_1_12_11_1_728 79 90
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 90 219 3 26 30 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 90 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 77 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 90 219 (Polychromatic418967fa.accept_12_4_6_3_1_332 76 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 90 219 3 25 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 90 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 74
  90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 90 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 73 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 90 219 3 24 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 90 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 71 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 90 219 (Polychromatic418967fa.accept_12_10_6_3_1_786 70 90 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 90 219 3 23 30 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 90 219
  (Polychromatic418967fa.accept_12_8_6_3_1_366 68 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 90 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 67 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 90 219 3 22 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 90 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 65 90
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 90 219
  (Polychromatic418967fa.accept_7_1_6_2_1_18 64 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 90 219 3 21 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 90 219 (Polychromatic418967fa.accept_12_2_6_3_1_331 62 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 90 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 90 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 90 219 3 20 30 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 90 219
  (Polychromatic418967fa.accept_7_3_6_2_1_90 59 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 90 219 (Polychromatic418967fa.accept_12_10_6_3_1_786 58 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 90 219 3 19 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 90 219 (Polychromatic418967fa.accept_11_1_2_10_1_1426
  56 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 90 219
  (Polychromatic418967fa.accept_20_15_10_19_1_10068 55 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 54 90 219 3 18 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 53 90 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 90 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 90 219
  (Polychromatic418967fa.accept_7_3_6_2_1_90 52 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 90 219 3 17 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 90 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 50 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 90 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 90 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 90 219 3 16 30 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 90 219
  (Polychromatic418967fa.accept_16_15_10_11_1_1727 47 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 90 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 46 90 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 90 219 3 15 30 73 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 90 219
  (Polychromatic418967fa.accept_12_8_6_3_1_366 44 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 90 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 43 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 90 219 3 14 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 90 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 90
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 90 219
  (Polychromatic418967fa.accept_12_4_6_3_1_332 40 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 90 219 3 13 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 90 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 38 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 90 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 90 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 90 219 3 12 30 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 90 219
  (Polychromatic418967fa.accept_20_15_10_19_1_10068 35 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 90 219 (Polychromatic418967fa.accept_11_1_2_10_1_1426 34 90 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 90 219 3 11 30 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 90 219
  (Polychromatic418967fa.accept_7_4_6_2_1_451 32 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 90 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 31 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 90 219 3 10 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 90 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 90
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 90 219
  (Polychromatic418967fa.accept_12_4_6_3_1_332 28 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 90 219 3 9 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 90 219 (Polychromatic418967fa.accept_12_2_6_3_1_331 26 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 90 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 90 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 90 219 3 8 30 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 90 219
  (Polychromatic418967fa.accept_11_1_2_10_1_1426 23 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 90 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 22 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 90 219 3 7 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 90 219 (Polychromatic418967fa.accept_12_8_6_3_1_366 20 90 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 90 219
  (Polychromatic418967fa.accept_22_19_2_21_1_12996 19 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 18 90 219 3 6 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 90 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 90 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 90 219 (Polychromatic418967fa.accept_12_4_6_3_1_332
  16 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 90 219 3 5 30 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 90 219
  (Polychromatic418967fa.accept_12_2_6_3_1_331 14 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 90 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 90 219 3 4 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 90 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 11 90 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 90 219
  (Polychromatic418967fa.accept_7_3_6_2_1_90 10 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 90 219 3 3 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 90 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 8 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 90 219 (Polychromatic418967fa.accept_13_7_12_11_1_1911 7 90 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 90 219 3 2 30 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 90 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 5 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 90 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 4 90 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 90 219 3 1 30 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 90 219 (Polychromatic418967fa.accept_12_2_6_3_1_331 2 90 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 90 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 1 90 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 90 219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  89 219 (allA_succ_of_accept 88 89 219 (accept_3_4 88 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 87 89 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 87 89 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 89 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 86 89 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 89 219 (accept_3_4 85 89 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 89 219 (Polychromatic418967fa.accept_16_4_9_11_1_7159
  84 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 89 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 83 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 89 219 (accept_3_4 82 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81
  89 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 81 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 89 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 80 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 89 219 (accept_3_4 79 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 89 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 78 89 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 89 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 77 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 89 219 (accept_3_4 76 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75
  89 219 (Polychromatic418967fa.accept_11_9_1_10_1_920 75 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 89 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 74 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 89 219 (accept_3_4 73 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 89 219 (Polychromatic418967fa.accept_15_12_14_9_1_778 72 89 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 89 219
  (Polychromatic418967fa.accept_22_5_1_21_1_8294 71 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 89 219 (accept_3_4 70 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69
  89 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 69 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 89 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 89 219 (accept_3_4 67 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 89 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 89 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 89 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 65 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 89 219 (accept_3_4 64 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63
  89 219 (Polychromatic418967fa.accept_14_7_5_9_1_2911 63 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 89 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 62 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 89 219 (accept_3_4 61 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 89 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 60 89 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 89 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 59 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 89 219 (accept_3_4 58 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  89 219 (Polychromatic418967fa.accept_11_2_1_10_1_196 57 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 89 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 89 219 (accept_3_4 55 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 89 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 89 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 89 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 53 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 89 219 (accept_3_4 52 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  89 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 51 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 89 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 50 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 89 219 (accept_3_4 49 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 89 219 (Polychromatic418967fa.accept_20_8_9_19_1_8713 48 89 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 89 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 47 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 89 219 (accept_3_4 46 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  89 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 45 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 89 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 89 219 (accept_3_4 43 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 89 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 89 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 89 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 41 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 89 219 (accept_3_4 40 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  89 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 39 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 89 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 89 219 (accept_3_4 37 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 89 219 (Polychromatic418967fa.accept_15_6_14_9_1_1471 36 89 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 89 219
  (Polychromatic418967fa.accept_11_2_1_10_1_196 35 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 89 219 (accept_3_4 34 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  89 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 33 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 89 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 89 219 (accept_3_4 31 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 89 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 89 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 89 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 29 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 89 219 (accept_3_4 28 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  89 219 (Polychromatic418967fa.accept_15_12_14_9_1_778 27 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 89 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 89 219 (accept_3_4 25 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 89 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 24 89 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 89 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 23 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 89 219 (accept_3_4 22 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  89 219 (Polychromatic418967fa.accept_12_9_5_3_1_782 21 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 89 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 89 219 (accept_3_4 19 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 89 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 89 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 89 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 17 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 89 219 (accept_3_4 16 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  89 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 89 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 89 219 (accept_3_4 13 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 89 219 (Polychromatic418967fa.accept_15_12_14_9_1_778 12 89 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 89 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 11 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 89 219 (accept_3_4 10 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  89 219 (Polychromatic418967fa.accept_11_9_1_10_1_920 9 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 89 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 89 219 (accept_3_4 7 89 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 89 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 89 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 89 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 5 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 89 219 (accept_3_4 4 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 89
  219 (Polychromatic418967fa.accept_7_3_5_2_1_17 3 89 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 89 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 89 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 89 219 (accept_3_4 1 89 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 89 219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 88 219 (allA_succ_of_accept 87 88 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 87 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 88 219 (accept_3_5 86 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 88 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 85 88 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 88 219
  (Polychromatic418967fa.accept_10_4_8_9_1_784 84 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 88 219 (accept_3_5 83 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82
  88 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 82 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 88 219 (Polychromatic418967fa.accept_10_1_8_9_1_787 81 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 88 219 (accept_3_5 80 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 88 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 79 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 88 219
  (Polychromatic418967fa.accept_9_6_7_3_1_436 78 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 88 219 (accept_3_5 77 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76
  88 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 76 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 88 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 75 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 88 219 (accept_3_5 74 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 88 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 88 219
  (Polychromatic418967fa.accept_14_2_4_9_1_2121 72 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 88 219 (accept_3_5 71 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  88 219 (Polychromatic418967fa.accept_27_16_7_3_1_12995 70 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 88 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 69 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 88 219 (accept_3_5 68 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 88 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 88 219
  (Polychromatic418967fa.accept_12_6_4_3_1_361 66 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 88 219 (accept_3_5 65 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  88 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 64 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 88 219 (Polychromatic418967fa.accept_15_3_13_9_1_3196 63 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 88 219 (accept_3_5 62 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 88 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 88 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 88 219
  (Polychromatic418967fa.accept_9_6_7_3_1_436 60 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 88 219 (accept_3_5 59 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  88 219 (Polychromatic418967fa.accept_9_4_7_3_1_43 58 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 88 219 (Polychromatic418967fa.accept_10_7_8_9_1_785 57 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 88 219 (accept_3_5 56 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 88 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 88 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 54 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 88 219 (accept_3_5 53 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  88 219 (Polychromatic418967fa.accept_15_7_13_9_1_1466 52 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 88 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 51 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 88 219 (accept_3_5 50 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 88 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 88 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 48 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 88 219 (accept_3_5 47 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  88 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 46 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 88 219 (Polychromatic418967fa.accept_16_13_8_11_1_4785 45 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 88 219 (accept_3_5 44 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 88 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 88 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 88 219
  (Polychromatic418967fa.accept_9_6_7_3_1_436 42 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 88 219 (accept_3_5 41 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  88 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 40 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 88 219 (Polychromatic418967fa.accept_21_18_4_9_1_8484 39 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 88 219 (accept_3_5 38 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 88 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 88 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 88 219
  (Polychromatic418967fa.accept_16_4_8_11_1_5961 36 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 88 219 (accept_3_5 35 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  88 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 34 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 88 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 33 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 88 219 (accept_3_5 32 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 88 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 88 219
  (Polychromatic418967fa.accept_12_6_4_3_1_361 30 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 88 219 (accept_3_5 29 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  88 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 28 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 88 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 27 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 88 219 (accept_3_5 26 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 88 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 88 219
  (Polychromatic418967fa.accept_9_6_7_3_1_436 24 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 88 219 (accept_3_5 23 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  88 219 (Polychromatic418967fa.accept_9_4_7_3_1_43 22 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 88 219 (Polychromatic418967fa.accept_10_1_8_9_1_787 21 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 88 219 (accept_3_5 20 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 88 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 88 219
  (Polychromatic418967fa.accept_12_6_4_3_1_361 18 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 88 219 (accept_3_5 17 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  88 219 (Polychromatic418967fa.accept_13_3_10_11_1_1293 16 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 88 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 15 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 88 219 (accept_3_5 14 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 88 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 88 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 12 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 88 219 (accept_3_5 11 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  88 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 10 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 88 219 (Polychromatic418967fa.accept_19_9_12_10_1_10393 9 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 88 219 (accept_3_5 8 88 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 88 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 88 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 88 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 6 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 88 219 (accept_3_5 5 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 88
  219 (Polychromatic418967fa.accept_9_4_7_3_1_43 4 88 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 88 219 (Polychromatic418967fa.accept_13_3_10_11_1_1293 3 88 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 88 219 (accept_3_5 2 88 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 88 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 88 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 88
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 87 219
  (allA_succ_of_accept 86 87 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 86 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 87 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 85 87 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 87 219 3 28 29 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 87 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 83 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 87 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 82 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 87 219 3 27 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 87 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 80
  87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 87 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 79 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 87 219 3 26 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 77 87 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 77 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 87 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 76 87 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 87 219 3 25 29 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 87 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 74 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 87 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 73 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 87 219 3 24 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 87 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 71
  87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 87 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 70 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 87 219 3 23 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 68 87 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 68 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 87 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 67 87 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 87 219 3 22 29 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 87 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 65 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 87 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 64 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 87 219 3 21 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 87 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 62
  87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 87 219
  (Polychromatic418967fa.accept_7_5_3_2_1_249 61 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 87 219 3 20 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 87 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 59 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 87 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 58 87 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 87 219 3 19 29 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 87 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 56 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 87 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 55 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 87 219 3 18 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 87 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 53
  87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 87 219
  (Polychromatic418967fa.accept_8_4_7_3_1_144 52 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 87 219 3 17 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 87 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 50 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 87 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 49 87 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 87 219 3 16 29 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 87 219
  (Polychromatic418967fa.accept_7_5_3_2_1_249 47 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 87 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 46 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 87 219 3 15 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 87 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 44
  87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 87 219
  (Polychromatic418967fa.accept_7_1_3_2_1_13 43 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 87 219 3 14 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 87 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 41 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 87 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 40 87 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 87 219 3 13 29 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 87 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 38 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 87 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 37 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 87 219 3 12 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 87 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 35
  87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 87 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 34 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 87 219 3 11 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 87 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 32 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 87 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 31 87 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 87 219 3 10 29 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 87 219
  (Polychromatic418967fa.accept_7_1_3_2_1_13 29 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 87 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 28 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 87 219 3 9 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 87 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 26 87 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 87 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 25 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 87 219 3 8 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 87 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 23 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 87 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 22 87 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 87 219 3 7 29 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 87 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 20 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 87 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 19 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 87 219 3 6 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 87 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 17 87 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 87 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 16 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 87 219 3 5 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 87 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 14 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 87 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 13 87 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 87 219 3 4 29 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 87 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 11 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 87 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 10 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 87 219 3 3 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 87 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 8 87 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 87 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 7 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 87 219 3 2 29 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 87 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 5 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 87 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 4 87 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 87 219 3 1 29 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 87 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 2 87 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 87 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 1 87 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 87
  219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 86 219
  (allA_succ_of_accept 85 86 219 (accept_3_4 85 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84
  86 219 (Polychromatic418967fa.accept_13_6_8_11_1_5398 84 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 86 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 83 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 86 219 (accept_3_4 82 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 86 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 81 86 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 86 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 80 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 86 219 (accept_3_4 79 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78
  86 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 78 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 86 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 77 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 86 219 (accept_3_4 76 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 86 219 (Polychromatic418967fa.accept_10_5_6_9_1_2235 75 86 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 86 219
  (Polychromatic418967fa.accept_9_2_5_3_1_37 74 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 86 219 (accept_3_4 73 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72
  86 219 (Polychromatic418967fa.accept_23_3_17_12_1_12994 72 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 86 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 86 219 (accept_3_4 70 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 86 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 86 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 86 219
  (Polychromatic418967fa.accept_13_3_8_11_1_1906 68 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 86 219 (accept_3_4 67 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66
  86 219 (Polychromatic418967fa.accept_12_6_2_3_1_354 66 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 86 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 65 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 86 219 (accept_3_4 64 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 86 219 (Polychromatic418967fa.accept_10_3_6_9_1_779 63 86 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 86 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 62 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 86 219 (accept_3_4 61 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60
  86 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 60 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 86 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 86 219 (accept_3_4 58 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 86 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 86 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 86 219
  (Polychromatic418967fa.accept_9_2_5_3_1_37 56 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 86 219 (accept_3_4 55 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  86 219 (Polychromatic418967fa.accept_12_6_2_3_1_354 54 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 86 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 86 219 (accept_3_4 52 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 86 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 51 86 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 86 219
  (Polychromatic418967fa.accept_15_5_11_9_1_4276 50 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 86 219 (accept_3_4 49 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  86 219 (Polychromatic418967fa.accept_13_9_8_11_1_725 48 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 86 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 86 219 (accept_3_4 46 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 86 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 86 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 86 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 44 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 86 219 (accept_3_4 43 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  86 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 42 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 86 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 86 219 (accept_3_4 40 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 86 219 (Polychromatic418967fa.accept_14_11_2_9_1_5873 39 86 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 86 219
  (Polychromatic418967fa.accept_9_2_5_3_1_37 38 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 86 219 (accept_3_4 37 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  86 219 (Polychromatic418967fa.accept_13_10_8_11_1_1985 36 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 86 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 86 219 (accept_3_4 34 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 86 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 86 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 86 219
  (Polychromatic418967fa.accept_13_6_8_11_1_5398 32 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 86 219 (accept_3_4 31 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  86 219 (Polychromatic418967fa.accept_11_8_9_10_1_503 30 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 86 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 86 219 (accept_3_4 28 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 86 219 (Polychromatic418967fa.accept_13_1_8_11_1_724 27 86 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 86 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 26 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 86 219 (accept_3_4 25 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  86 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 24 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 86 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 86 219 (accept_3_4 22 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 86 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 86 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 86 219
  (Polychromatic418967fa.accept_9_2_5_3_1_37 20 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 86 219 (accept_3_4 19 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  86 219 (Polychromatic418967fa.accept_12_6_2_3_1_354 18 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 86 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 86 219 (accept_3_4 16 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 86 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 15 86 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 86 219
  (Polychromatic418967fa.accept_13_1_8_11_1_724 14 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 86 219 (accept_3_4 13 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  86 219 (Polychromatic418967fa.accept_11_1_9_10_1_184 12 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 86 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 86 219 (accept_3_4 10 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 86 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 86 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 86 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 8 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 86 219 (accept_3_4 7 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 86
  219 (Polychromatic418967fa.accept_9_6_5_3_1_205 6 86 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 86 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 86 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 86 219 (accept_3_4 4 86 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 86 219 (Polychromatic418967fa.accept_10_3_6_9_1_779 3 86 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 86 219 (Polychromatic418967fa.accept_9_2_5_3_1_37 2 86
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 86 219 (accept_3_4 1 86 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 86
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 85 219
  (allA_succ_of_accept 84 85 219 (Polychromatic418967fa.accept_10_4_5_9_1_1231 84 85 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 85 219 (accept_3_5 83 85 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 85 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 82 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 85 219 (Polychromatic418967fa.accept_10_1_5_9_1_157
  81 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 85 219 (accept_3_5 80
  85 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 85 219
  (Polychromatic418967fa.accept_9_7_4_3_1_204 79 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 85 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 78 85 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 85 219 (accept_3_5 77 85 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 85 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 85 219 (Polychromatic418967fa.accept_11_9_8_10_1_934
  75 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 85 219 (accept_3_5 74
  85 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 85 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 73 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 85 219 (Polychromatic418967fa.accept_15_12_10_9_1_798 72 85 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 85 219 (accept_3_5 71 85 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 85 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 85 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 69
  85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 85 219 (accept_3_5 68 85
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 85 219
  (Polychromatic418967fa.accept_29_9_27_16_1_12993 67 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 85 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 85 219 (accept_3_5 65 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 85 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 85 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 85 219
  (Polychromatic418967fa.accept_15_3_10_9_1_769 63 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 85 219 (accept_3_5 62 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  85 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 61 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 85 219 (Polychromatic418967fa.accept_9_6_4_3_1_203 60 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 85 219 (accept_3_5 59 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 85 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 85 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 85 219
  (Polychromatic418967fa.accept_12_9_1_3_1_350 57 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 85 219 (accept_3_5 56 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  85 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 55 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 85 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 85 219 (accept_3_5 53 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 85 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 85 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 85 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 51 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 85 219 (accept_3_5 50 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  85 219 (Polychromatic418967fa.accept_15_4_10_9_1_4298 49 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 85 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 48 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 85 219 (accept_3_5 47 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 85 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 85 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 85 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 45 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 85 219 (accept_3_5 44 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  85 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 43 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 85 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 85 219 (accept_3_5 41 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 85 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 85 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 85 219
  (Polychromatic418967fa.accept_16_7_5_11_1_4777 39 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 85 219 (accept_3_5 38 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  85 219 (Polychromatic418967fa.accept_9_1_4_3_1_201 37 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 85 219 (Polychromatic418967fa.accept_10_6_5_9_1_1233 36 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 85 219 (accept_3_5 35 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 85 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 85 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 85 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 33 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 85 219 (accept_3_5 32 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  85 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 31 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 85 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 85 219 (accept_3_5 29 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 85 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 85 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 85 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 27 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 85 219 (accept_3_5 26 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  85 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 25 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 85 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 24 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 85 219 (accept_3_5 23 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 85 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 85 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 85 219
  (Polychromatic418967fa.accept_10_1_5_9_1_157 21 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 85 219 (accept_3_5 20 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  85 219 (Polychromatic418967fa.accept_9_1_4_3_1_201 19 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 85 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 85 219 (accept_3_5 17 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 85 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 85 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 85 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 15 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 85 219 (accept_3_5 14 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  85 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 13 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 85 219 (Polychromatic418967fa.accept_13_12_7_11_1_1935 12 85 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 85 219 (accept_3_5 11 85 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 85 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 85 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 85 219
  (Polychromatic418967fa.accept_11_9_8_10_1_934 9 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 85 219 (accept_3_5 8 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 85
  219 (Polychromatic418967fa.accept_9_7_4_3_1_204 7 85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 85 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 85 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 85 219 (accept_3_5 5 85 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 85 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 85 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 85 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 3
  85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 85 219 (accept_3_5 2 85 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 85 219 (Polychromatic418967fa.accept_9_1_4_3_1_201 1
  85 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 85
  219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 84 219
  (allA_succ_of_accept 83 84 219 (Polychromatic418967fa.accept_10_3_4_9_1_15 83 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 84 219 (Polychromatic418967fa.accept_13_4_6_11_1_2017 82 84
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 84 219 3 27 28 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 84 219
  (Polychromatic418967fa.accept_11_3_7_10_1_180 80 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 84 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 79 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 84 219 3 26 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 84 219
  (Polychromatic418967fa.accept_22_11_18_21_1_12992 77 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 84 219 (Polychromatic418967fa.accept_16_12_4_11_1_3710 76 84 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 84 219 3 25 28 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 84 219
  (Polychromatic418967fa.accept_18_2_12_3_1_2707 74 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 84 219 (Polychromatic418967fa.accept_10_3_4_9_1_15 73 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 84 219 3 24 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 84 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 71
  84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 84 219
  (Polychromatic418967fa.accept_13_5_6_11_1_1933 70 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 84 219 3 23 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 68 84 219 (Polychromatic418967fa.accept_10_8_4_9_1_1229 68 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 84 219 (Polychromatic418967fa.accept_18_13_12_3_1_3857 67 84
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 84 219 3 22 28 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 84 219
  (Polychromatic418967fa.accept_10_5_4_9_1_420 65 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 84 219 (Polychromatic418967fa.accept_23_18_15_12_1_12991 64 84 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 84 219 3 21 28 73 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 84 219
  (Polychromatic418967fa.accept_17_11_16_15_1_5467 62 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 84 219 (Polychromatic418967fa.accept_18_7_12_3_1_804 61 84 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 84 219 3 20 28 73 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 84 219
  (Polychromatic418967fa.accept_19_2_8_10_1_11683 59 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 84 219 (Polychromatic418967fa.accept_10_8_4_9_1_1229 58 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 84 219 3 19 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 84 219 (Polychromatic418967fa.accept_13_4_6_11_1_2017
  56 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 84 219
  (Polychromatic418967fa.accept_8_7_4_3_1_156 55 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 84 219 3 18 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 84 219 (Polychromatic418967fa.accept_10_3_4_9_1_15 53 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 84 219 (Polychromatic418967fa.accept_17_1_16_15_1_4315 52 84
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 84 219 3 17 28 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 84 219
  (Polychromatic418967fa.accept_18_14_12_3_1_5103 50 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 84 219 (Polychromatic418967fa.accept_18_13_12_3_1_3857 49 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 84 219 3 16 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 84 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 47
  84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 84 219
  (Polychromatic418967fa.accept_25_21_9_19_1_12990 46 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 45 84 219 3 15 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 44 84 219 (Polychromatic418967fa.accept_13_5_6_11_1_1933 44 84 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 84 219
  (Polychromatic418967fa.accept_10_3_4_9_1_15 43 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 84 219 3 14 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 84 219 (Polychromatic418967fa.accept_16_9_4_11_1_2661 41 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 84 219 (Polychromatic418967fa.accept_16_8_4_11_1_2687 40 84
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 84 219 3 13 28 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 84 219
  (Polychromatic418967fa.accept_10_8_4_9_1_1229 38 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 84 219 (Polychromatic418967fa.accept_18_1_12_3_1_6426 37 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 84 219 3 12 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 84 219 (Polychromatic418967fa.accept_10_5_4_9_1_420 35
  84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 84 219
  (Polychromatic418967fa.accept_13_8_6_11_1_1979 34 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 84 219 3 11 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 84 219 (Polychromatic418967fa.accept_18_14_12_3_1_5103 32 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 84 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 31 84 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 84 219 3 10 28 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 84 219
  (Polychromatic418967fa.accept_20_9_4_19_1_10052 29 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 84 219 (Polychromatic418967fa.accept_10_8_4_9_1_1229 28 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 84 219 3 9 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 84 219 (Polychromatic418967fa.accept_18_8_12_3_1_2708 26 84 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 84 219
  (Polychromatic418967fa.accept_10_5_4_9_1_420 25 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 84 219 3 8 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 84 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 23 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 84 219 (Polychromatic418967fa.accept_16_6_4_11_1_1719 22 84
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 84 219 3 7 28 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 84 219
  (Polychromatic418967fa.accept_18_2_12_3_1_2707 20 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 84 219 (Polychromatic418967fa.accept_18_1_12_3_1_6426 19 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 84 219 3 6 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 84 219 (Polychromatic418967fa.accept_13_4_6_11_1_2017 17 84 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 84 219
  (Polychromatic418967fa.accept_19_16_8_10_1_7431 16 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 84 219 3 5 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 84 219 (Polychromatic418967fa.accept_11_3_7_10_1_180 14 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 84 219 (Polychromatic418967fa.accept_10_3_4_9_1_15 13 84 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 84 219 3 4 28 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 84 219
  (Polychromatic418967fa.accept_17_11_16_15_1_5467 11 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 84 219 (Polychromatic418967fa.accept_22_10_18_21_1_8227 10 84 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 84 219 3 3 28 73 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 84 219
  (Polychromatic418967fa.accept_10_8_4_9_1_1229 8 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 84 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 7 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 84 219 3 2 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 84 219 (Polychromatic418967fa.accept_10_5_4_9_1_420 5 84 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 84 219
  (Polychromatic418967fa.accept_13_4_6_11_1_2017 4 84 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 84 219 3 1 28 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 84 219 (Polychromatic418967fa.accept_18_2_12_3_1_2707 2 84 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 84 219 (Polychromatic418967fa.accept_17_1_16_15_1_4315 1 84 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 84
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 83 219
  (allA_succ_of_accept 82 83 219 (accept_3_4 82 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81
  83 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 81 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 83 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 80 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 83 219 (accept_3_4 79 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 83 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 78 83 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 83 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 77 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 83 219 (accept_3_4 76 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75
  83 219 (Polychromatic418967fa.accept_19_18_7_10_1_9001 75 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 83 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 74 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 83 219 (accept_3_4 73 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 83 219 (Polychromatic418967fa.accept_13_7_5_11_1_1927 72 83 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 83 219
  (Polychromatic418967fa.accept_7_1_6_2_1_18 71 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 83 219 (accept_3_4 70 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69
  83 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 69 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 83 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 83 219 (accept_3_4 67 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 83 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 66 83 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 83 219
  (Polychromatic418967fa.accept_21_2_20_9_1_2507 65 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 83 219 (accept_3_4 64 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63
  83 219 (Polychromatic418967fa.accept_15_3_8_9_1_795 63 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 83 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 62 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 83 219 (accept_3_4 61 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 83 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 60 83 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 83 219
  (Polychromatic418967fa.accept_7_3_6_2_1_90 59 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 83 219 (accept_3_4 58 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  83 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 57 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 83 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 83 219 (accept_3_4 55 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 83 219 (Polychromatic418967fa.accept_10_4_3_9_1_1262 54 83 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 83 219
  (Polychromatic418967fa.accept_7_4_6_2_1_451 53 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 83 219 (accept_3_4 52 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  83 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 51 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 83 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 50 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 83 219 (accept_3_4 49 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 83 219 (Polychromatic418967fa.accept_15_3_8_9_1_795 48 83 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 83 219
  (Polychromatic418967fa.accept_15_2_8_9_1_4294 47 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 83 219 (accept_3_4 46 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  83 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 45 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 83 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 83 219 (accept_3_4 43 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 83 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 42 83 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 83 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 41 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 83 219 (accept_3_4 40 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  83 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 39 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 83 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 38 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 83 219 (accept_3_4 37 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 83 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 36 83 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 83 219
  (Polychromatic418967fa.accept_9_8_2_3_1_447 35 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 83 219 (accept_3_4 34 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  83 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 33 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 83 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 83 219 (accept_3_4 31 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 83 219 (Polychromatic418967fa.accept_16_14_3_11_1_5969 30 83 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 83 219
  (Polychromatic418967fa.accept_7_1_6_2_1_18 29 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 83 219 (accept_3_4 28 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  83 219 (Polychromatic418967fa.accept_11_5_6_10_1_1432 27 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 83 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 83 219 (accept_3_4 25 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 83 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 24 83 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 83 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 23 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 83 219 (accept_3_4 22 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  83 219 (Polychromatic418967fa.accept_12_9_11_3_1_772 21 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 83 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 83 219 (accept_3_4 19 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 83 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 18 83 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 83 219
  (Polychromatic418967fa.accept_7_3_6_2_1_90 17 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 83 219 (accept_3_4 16 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  83 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 15 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 83 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 83 219 (accept_3_4 13 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 83 219 (Polychromatic418967fa.accept_21_12_20_9_1_12989 12 83 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 83 219
  (Polychromatic418967fa.accept_7_4_6_2_1_451 11 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 83 219 (accept_3_4 10 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  83 219 (Polychromatic418967fa.accept_12_9_11_3_1_772 9 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 83 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 83 219 (accept_3_4 7 83 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 83 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 6 83 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 83 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 5 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 83 219 (accept_3_4 4 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 83
  219 (Polychromatic418967fa.accept_7_3_6_2_1_90 3 83 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 83 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 83 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 83 219 (accept_3_4 1 83 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 83 219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 82 219 (allA_succ_of_accept 81 82 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 81 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 82 219 (accept_3_5 80 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 82 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 79 82 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 82 219
  (Polychromatic418967fa.accept_9_6_1_3_1_191 78 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 82 219 (accept_3_5 77 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76
  82 219 (Polychromatic418967fa.accept_9_4_1_3_1_190 76 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 82 219 (Polychromatic418967fa.accept_13_10_4_11_1_1969 75 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 82 219 (accept_3_5 74 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 82 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 82 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 82 219
  (Polychromatic418967fa.accept_11_6_5_10_1_2724 72 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 82 219 (accept_3_5 71 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  82 219 (Polychromatic418967fa.accept_9_7_1_3_1_443 70 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 82 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 82 219 (accept_3_5 68 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 82 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 82 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 66 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 82 219 (accept_3_5 65 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  82 219 (Polychromatic418967fa.accept_13_12_4_11_1_1925 64 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 82 219 (Polychromatic418967fa.accept_14_7_12_9_1_2926 63 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 82 219 (accept_3_5 62 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 82 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 82 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 82 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 60 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 82 219 (accept_3_5 59 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  82 219 (Polychromatic418967fa.accept_9_4_1_3_1_190 58 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 82 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 82 219 (accept_3_5 56 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 82 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 82 219
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 54 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 82 219 (accept_3_5 53 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  82 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 52 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 82 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 51 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 82 219 (accept_3_5 50 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 82 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 82 219
  (Polychromatic418967fa.accept_11_4_5_10_1_926 48 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 82 219 (accept_3_5 47 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  82 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 46 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 82 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 82 219 (accept_3_5 44 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 82 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 82 219
  (Polychromatic418967fa.accept_9_6_1_3_1_191 42 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 82 219 (accept_3_5 41 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  82 219 (Polychromatic418967fa.accept_9_4_1_3_1_190 40 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 82 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 39 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 82 219 (accept_3_5 38 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 82 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 82 219
  (Polychromatic418967fa.accept_13_10_4_11_1_1969 36 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 82 219 (accept_3_5 35 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  82 219 (Polychromatic418967fa.accept_9_7_1_3_1_443 34 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 82 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 82 219 (accept_3_5 32 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 82 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 82 219
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 30 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 82 219 (accept_3_5 29 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  82 219 (Polychromatic418967fa.accept_11_6_5_10_1_2724 28 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 82 219 (Polychromatic418967fa.accept_10_7_2_9_1_775 27 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 82 219 (accept_3_5 26 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 82 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 82 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 24 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 82 219 (accept_3_5 23 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  82 219 (Polychromatic418967fa.accept_9_4_1_3_1_190 22 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 82 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 82 219 (accept_3_5 20 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 82 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 82 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 18 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 82 219 (accept_3_5 17 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  82 219 (Polychromatic418967fa.accept_9_7_1_3_1_443 16 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 82 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 15 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 82 219 (accept_3_5 14 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 82 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 82 219
  (Polychromatic418967fa.accept_13_12_4_11_1_1925 12 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 82 219 (accept_3_5 11 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  82 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 10 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 82 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 82 219 (accept_3_5 8 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 82 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 82 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 82 219
  (Polychromatic418967fa.accept_9_6_1_3_1_191 6 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 82 219 (accept_3_5 5 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 82
  219 (Polychromatic418967fa.accept_7_4_5_2_1_243 4 82 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 82 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 3 82 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 82 219 (accept_3_5 2 82 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 82 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 82 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 82
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 81 219
  (allA_succ_of_accept 80 81 219 (Polychromatic418967fa.accept_13_2_3_11_1_1287 80 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 81 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 79 81 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 81 219 3 26 27 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 81 219
  (Polychromatic418967fa.accept_12_5_9_3_1_85 77 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 81 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 76 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 81 219 3 25 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 81 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 74
  81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 81 219
  (Polychromatic418967fa.accept_12_1_9_3_1_370 73 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 81 219 3 24 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 81 219 (Polychromatic418967fa.accept_11_5_4_10_1_524 71 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 81 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 81 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 81 219 3 23 27 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 81 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 68 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 81 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 67 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 81 219 3 22 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 81 219 (Polychromatic418967fa.accept_10_5_1_9_1_791 65
  81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 81 219
  (Polychromatic418967fa.accept_15_4_6_9_1_2269 64 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 81 219 3 21 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 81 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 62 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 81 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 61 81 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 81 219 3 20 27 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 81 219
  (Polychromatic418967fa.accept_12_11_9_3_1_792 59 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 81 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 81 219 3 19 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 81 219 (Polychromatic418967fa.accept_15_11_6_9_1_3236
  56 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 81 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 55 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 81 219 3 18 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 81 219 (Polychromatic418967fa.accept_12_5_9_3_1_85 53 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 81 219 (Polychromatic418967fa.accept_10_2_1_9_1_1248 52 81 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 81 219 3 17 27 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 81 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 50 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 81 219 (Polychromatic418967fa.accept_11_5_4_10_1_524 49 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 81 219 3 16 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 81 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 47
  81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 81 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 46 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 81 219 3 15 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 81 219 (Polychromatic418967fa.accept_13_5_3_11_1_1288 44 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 81 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 43 81 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 81 219 3 14 27 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 81 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 41 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 81 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 40 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 81 219 3 13 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 81 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 38
  81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 81 219
  (Polychromatic418967fa.accept_12_1_9_3_1_370 37 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 81 219 3 12 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 81 219 (Polychromatic418967fa.accept_10_5_1_9_1_791 35 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 81 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 81 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 81 219 3 11 27 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 81 219
  (Polychromatic418967fa.accept_10_2_1_9_1_1248 32 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 81 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 31 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 81 219 3 10 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 81 219 (Polychromatic418967fa.accept_12_5_9_3_1_85 29
  81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 81 219
  (Polychromatic418967fa.accept_10_8_1_9_1_413 28 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 81 219 3 9 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 81 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 81 219 (Polychromatic418967fa.accept_10_5_1_9_1_791 25 81 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 81 219 3 8 27 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 81 219
  (Polychromatic418967fa.accept_12_11_9_3_1_792 23 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 81 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 81 219 3 7 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 81 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 20 81 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 81 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 19 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 81 219 3 6 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 81 219 (Polychromatic418967fa.accept_12_5_9_3_1_85 17 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 81 219 (Polychromatic418967fa.accept_11_5_4_10_1_524 16 81 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 81 219 3 5 27 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 81 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 14 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 81 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 13 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 81 219 3 4 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 81 219 (Polychromatic418967fa.accept_12_11_9_3_1_792 11 81 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 81 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 10 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 81 219 3 3 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 81 219 (Polychromatic418967fa.accept_10_8_1_9_1_413 8 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 81 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 7 81 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 81 219 3 2 27 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 81 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 5 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 81 219 (Polychromatic418967fa.accept_15_4_6_9_1_2269 4 81 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 81 219 3 1 27 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 81 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 81 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 81 219
  (Polychromatic418967fa.accept_12_1_9_3_1_370 1 81 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 81 219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 80 219
  (allA_succ_of_accept 79 80 219 (accept_3_4 79 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78
  80 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 78 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 80 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 77 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 80 219 (accept_3_4 76 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 80 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 75 80 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 80 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 74 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 80 219 (accept_3_4 73 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72
  80 219 (Polychromatic418967fa.accept_15_12_5_9_1_3234 72 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 80 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 80 219 (accept_3_4 70 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 80 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 69 80 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 80 219
  (Polychromatic418967fa.accept_7_5_3_2_1_249 68 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 80 219 (accept_3_4 67 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66
  80 219 (Polychromatic418967fa.accept_12_6_8_3_1_82 66 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 80 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 65 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 80 219 (accept_3_4 64 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 80 219 (Polychromatic418967fa.accept_15_3_5_9_1_764 63 80 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 80 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 62 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 80 219 (accept_3_4 61 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60
  80 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 60 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 80 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 80 219 (accept_3_4 58 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 80 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 57 80 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 80 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 56 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 80 219 (accept_3_4 55 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  80 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 54 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 80 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 80 219 (accept_3_4 52 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 80 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 51 80 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 80 219
  (Polychromatic418967fa.accept_7_1_3_2_1_13 50 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 80 219 (accept_3_4 49 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  80 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 48 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 80 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 80 219 (accept_3_4 46 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 80 219 (Polychromatic418967fa.accept_18_9_8_3_1_2702 45 80 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 80 219
  (Polychromatic418967fa.accept_15_14_5_9_1_2284 44 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 80 219 (accept_3_4 43 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  80 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 42 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 80 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 80 219 (accept_3_4 40 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 80 219 (Polychromatic418967fa.accept_19_1_4_10_1_12988 39 80 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 80 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 38 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 80 219 (accept_3_4 37 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  80 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 36 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 80 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 80 219 (accept_3_4 34 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 80 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 33 80 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 80 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 32 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 80 219 (accept_3_4 31 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  80 219 (Polychromatic418967fa.accept_12_6_8_3_1_82 30 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 80 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 80 219 (accept_3_4 28 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 80 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 27 80 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 80 219
  (Polychromatic418967fa.accept_7_5_3_2_1_249 26 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 80 219 (accept_3_4 25 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  80 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 24 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 80 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 80 219 (accept_3_4 22 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 80 219 (Polychromatic418967fa.accept_32_21_16_27_1_12987 21 80 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 80 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 20 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 80 219 (accept_3_4 19 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  80 219 (Polychromatic418967fa.accept_11_7_3_10_1_1461 18 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 80 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 80 219 (accept_3_4 16 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 80 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 15 80 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 80 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 14 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 80 219 (accept_3_4 13 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  80 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 12 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 80 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 80 219 (accept_3_4 10 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 80 219 (Polychromatic418967fa.accept_13_9_2_11_1_1964 9 80 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 80 219
  (Polychromatic418967fa.accept_7_1_3_2_1_13 8 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 80 219 (accept_3_4 7 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 80
  219 (Polychromatic418967fa.accept_7_6_3_2_1_461 6 80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 80 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 80 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 80 219 (accept_3_4 4 80 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 80 219 (Polychromatic418967fa.accept_13_3_2_11_1_1999 3 80 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 80 219 (Polychromatic418967fa.accept_9_2_8_3_1_181 2
  80 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 80 219 (accept_3_4 1 80 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 80
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 79 219
  (allA_succ_of_accept 78 79 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 78 79 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 79 219 (accept_3_5 77 79 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 79 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 79 219
  (Polychromatic418967fa.accept_13_10_1_11_1_1961 75 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 79 219 (accept_3_5 74 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73
  79 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 73 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 79 219 (Polychromatic418967fa.accept_13_7_1_11_1_732 72 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 79 219 (accept_3_5 71 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 79 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 70 79 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 79 219
  (Polychromatic418967fa.accept_9_6_7_3_1_436 69 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 79 219 (accept_3_5 68 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67
  79 219 (Polychromatic418967fa.accept_9_4_7_3_1_43 67 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 79 219 (Polychromatic418967fa.accept_15_6_4_9_1_1438 66 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 79 219 (accept_3_5 65 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 79 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 79 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 79 219
  (Polychromatic418967fa.accept_18_9_7_3_1_3871 63 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 79 219 (accept_3_5 62 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  79 219 (Polychromatic418967fa.accept_13_9_1_11_1_275 61 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 79 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 60 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 79 219 (accept_3_5 59 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 79 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 58 79 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 79 219
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 57 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 79 219 (accept_3_5 56 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  79 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 55 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 79 219 (Polychromatic418967fa.accept_21_12_16_9_1_8497 54 79 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 79 219 (accept_3_5 53 79 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 79 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 79 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 79 219
  (Polychromatic418967fa.accept_9_6_7_3_1_436 51 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 79 219 (accept_3_5 50 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  79 219 (Polychromatic418967fa.accept_9_4_7_3_1_43 49 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 79 219 (Polychromatic418967fa.accept_13_9_1_11_1_275 48 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 79 219 (accept_3_5 47 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 79 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 79 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 79 219
  (Polychromatic418967fa.accept_11_1_2_10_1_1426 45 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 79 219 (accept_3_5 44 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  79 219 (Polychromatic418967fa.accept_15_13_4_9_1_2283 43 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 79 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 42 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 79 219 (accept_3_5 41 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 79 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 79 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 79 219
  (Polychromatic418967fa.accept_16_7_15_11_1_951 39 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 79 219 (accept_3_5 38 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  79 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 37 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 79 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 36 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 79 219 (accept_3_5 35 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 79 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 79 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 79 219
  (Polychromatic418967fa.accept_9_6_7_3_1_436 33 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 79 219 (accept_3_5 32 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  79 219 (Polychromatic418967fa.accept_9_4_7_3_1_43 31 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 79 219 (Polychromatic418967fa.accept_17_13_11_15_1_5556 30 79 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 79 219 (accept_3_5 29 79 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 79 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 79 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 79 219
  (Polychromatic418967fa.accept_15_12_4_9_1_3204 27 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 79 219 (accept_3_5 26 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  79 219 (Polychromatic418967fa.accept_13_12_1_11_1_1917 25 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 79 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 24 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 79 219 (accept_3_5 23 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 79 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 79 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 79 219
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 21 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 79 219 (accept_3_5 20 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  79 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 19 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 79 219 (Polychromatic418967fa.accept_25_18_4_19_1_12986 18 79 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 79 219 (accept_3_5 17 79 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 79 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 79 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 79 219
  (Polychromatic418967fa.accept_9_6_7_3_1_436 15 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 79 219 (accept_3_5 14 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  79 219 (Polychromatic418967fa.accept_9_4_7_3_1_43 13 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 79 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 12 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 79 219 (accept_3_5 11 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 79 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 79 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 79 219
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 9 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 79 219 (accept_3_5 8 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 79
  219 (Polychromatic418967fa.accept_13_7_1_11_1_732 7 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 79 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 6 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 79 219 (accept_3_5 5 79 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 79 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 79 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 79 219
  (Polychromatic418967fa.accept_13_3_1_11_1_1268 3 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 79 219 (accept_3_5 2 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 79
  219 (Polychromatic418967fa.accept_9_1_7_3_1_41 1 79 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 79 219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 78 219
  (allA_succ_of_accept 77 78 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 77 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 78 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 76 78 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 78 219 3 25 26 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 78 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 74 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 78 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 78 219 3 24 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 78 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 71
  78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 78 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 70 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 78 219 3 23 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 68 78 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 68 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 78 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 67 78 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 78 219 3 22 26 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 78 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 65 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 78 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 64 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 78 219 3 21 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 78 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 62
  78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 78 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 61 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 78 219 3 20 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 78 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 59 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 78 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 58 78 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 78 219 3 19 26 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 78 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 56 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 78 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 55 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 78 219 3 18 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 78 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 78
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 78 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 52 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 78 219 3 17 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 78 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 50 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 78 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 78 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 78 219 3 16 26 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 78 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 47 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 78 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 46 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 78 219 3 15 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 78 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 44
  78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 78 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 43 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 78 219 3 14 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 78 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 78 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 40 78 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 78 219 3 13 26 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 78 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 38 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 78 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 78 219 3 12 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 78 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 35
  78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 78 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 34 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 78 219 3 11 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 78 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 32 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 78 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 31 78 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 78 219 3 10 26 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 78 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 29 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 78 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 28 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 78 219 3 9 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 78 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 26 78 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 78 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 25 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 78 219 3 8 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 78 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 23 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 78 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 22 78 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 78 219 3 7 26 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 78 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 20 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 78 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 19 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 78 219 3 6 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 78 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 78 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 78 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 16 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 78 219 3 5 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 78 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 14 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 78 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 78 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 78 219 3 4 26 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 78 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 11 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 78 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 10 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 78 219 3 3 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 78 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 8 78 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 78 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 7 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 78 219 3 2 26 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 78 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 78 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 4 78 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 78 219 3 1 26 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 78 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 2 78 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 78 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 78 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 78
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 77 219
  (allA_succ_of_accept 76 77 219 (accept_3_4 76 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75
  77 219 (Polychromatic418967fa.accept_13_10_12_11_1_731 75 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 77 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 74 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 77 219 (accept_3_4 73 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 77 219 (Polychromatic418967fa.accept_10_2_7_9_1_783 72 77 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 77 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 71 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 77 219 (accept_3_4 70 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69
  77 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 69 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 77 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 77 219 (accept_3_4 67 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 77 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 77 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 77 219
  (Polychromatic418967fa.accept_9_2_5_3_1_37 65 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 77 219 (accept_3_4 64 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63
  77 219 (Polychromatic418967fa.accept_19_6_1_10_1_7449 63 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 77 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 62 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 77 219 (accept_3_4 61 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 77 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 60 77 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 77 219
  (Polychromatic418967fa.accept_13_7_12_11_1_1911 59 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 77 219 (accept_3_4 58 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  77 219 (Polychromatic418967fa.accept_12_9_5_3_1_782 57 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 77 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 77 219 (accept_3_4 55 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 77 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 77 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 77 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 53 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 77 219 (accept_3_4 52 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  77 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 51 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 77 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 50 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 77 219 (accept_3_4 49 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 77 219 (Polychromatic418967fa.accept_10_8_7_9_1_425 48 77 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 77 219
  (Polychromatic418967fa.accept_9_2_5_3_1_37 47 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 77 219 (accept_3_4 46 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  77 219 (Polychromatic418967fa.accept_12_9_5_3_1_782 45 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 77 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 77 219 (accept_3_4 43 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 77 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 77 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 77 219
  (Polychromatic418967fa.accept_15_11_2_9_1_1480 41 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 77 219 (accept_3_4 40 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  77 219 (Polychromatic418967fa.accept_21_18_14_9_1_5351 39 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 77 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 77 219 (accept_3_4 37 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 77 219 (Polychromatic418967fa.accept_13_10_12_11_1_731 36 77 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 77 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 35 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 77 219 (accept_3_4 34 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  77 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 33 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 77 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 77 219 (accept_3_4 31 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 77 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 77 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 77 219
  (Polychromatic418967fa.accept_9_2_5_3_1_37 29 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 77 219 (accept_3_4 28 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  77 219 (Polychromatic418967fa.accept_13_1_12_11_1_728 27 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 77 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 77 219 (accept_3_4 25 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 77 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 24 77 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 77 219
  (Polychromatic418967fa.accept_13_10_12_11_1_731 23 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 77 219 (accept_3_4 22 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  77 219 (Polychromatic418967fa.accept_12_9_5_3_1_782 21 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 77 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 77 219 (accept_3_4 19 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 77 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 77 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 77 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 17 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 77 219 (accept_3_4 16 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  77 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 15 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 77 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 77 219 (accept_3_4 13 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 77 219 (Polychromatic418967fa.accept_10_2_7_9_1_783 12 77 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 77 219
  (Polychromatic418967fa.accept_9_2_5_3_1_37 11 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 77 219 (accept_3_4 10 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  77 219 (Polychromatic418967fa.accept_12_9_5_3_1_782 9 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 77 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 77 219 (accept_3_4 7 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 77 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 77 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 77 219
  (Polychromatic418967fa.accept_14_5_7_9_1_3828 5 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 77 219 (accept_3_4 4 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 77
  219 (Polychromatic418967fa.accept_19_3_1_10_1_2193 3 77 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 77 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 77 219 (accept_3_4 1 77 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 77 219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 76 219 (allA_succ_of_accept 75 76 219 (Polychromatic418967fa.accept_10_5_6_9_1_2235 75 76 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 76 219 (accept_3_5 74 76 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 76 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 76 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 76 219
  (Polychromatic418967fa.accept_16_8_12_11_1_3697 72 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 76 219 (accept_3_5 71 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  76 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 70 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 76 219 (Polychromatic418967fa.accept_9_6_4_3_1_203 69 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 76 219 (accept_3_5 68 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 76 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 76 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 76 219
  (Polychromatic418967fa.accept_7_3_6_2_1_90 66 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 76 219 (accept_3_5 65 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  76 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 64 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 76 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 63 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 76 219 (accept_3_5 62 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 76 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 76 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 76 219
  (Polychromatic418967fa.accept_7_4_6_2_1_451 60 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 76 219 (accept_3_5 59 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  76 219 (Polychromatic418967fa.accept_16_10_12_11_1_346 58 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 76 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 57 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 76 219 (accept_3_5 56 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 76 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 76 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 76 219
  (Polychromatic418967fa.accept_12_6_4_3_1_361 54 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 76 219 (accept_3_5 53 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  76 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 52 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 76 219 (Polychromatic418967fa.accept_9_6_4_3_1_203 51 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 76 219 (accept_3_5 50 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 76 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 76 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 76 219
  (Polychromatic418967fa.accept_21_6_13_9_1_12985 48 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 76 219 (accept_3_5 47 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  76 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 46 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 76 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 45 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 76 219 (accept_3_5 44 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 76 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 76 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 76 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 42 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 76 219 (accept_3_5 41 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  76 219 (Polychromatic418967fa.accept_15_10_1_9_1_5356 40 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 76 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 39 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 76 219 (accept_3_5 38 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 76 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 76 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 76 219
  (Polychromatic418967fa.accept_7_1_6_2_1_18 36 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 76 219 (accept_3_5 35 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  76 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 34 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 76 219 (Polychromatic418967fa.accept_9_6_4_3_1_203 33 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 76 219 (accept_3_5 32 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 76 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 76 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 76 219
  (Polychromatic418967fa.accept_12_6_4_3_1_361 30 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 76 219 (accept_3_5 29 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  76 219 (Polychromatic418967fa.accept_9_1_4_3_1_201 28 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 76 219 (Polychromatic418967fa.accept_17_10_8_15_1_8104 27 76 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 76 219 (accept_3_5 26 76 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 76 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 76 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 76 219
  (Polychromatic418967fa.accept_7_3_6_2_1_90 24 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 76 219 (accept_3_5 23 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  76 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 22 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 76 219 (Polychromatic418967fa.accept_15_6_1_9_1_1476 21 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 76 219 (accept_3_5 20 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 76 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 76 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 76 219
  (Polychromatic418967fa.accept_7_4_6_2_1_451 18 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 76 219 (accept_3_5 17 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  76 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 16 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 76 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 15 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 76 219 (accept_3_5 14 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 76 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 76 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 76 219
  (Polychromatic418967fa.accept_21_12_13_9_1_2482 12 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 76 219 (accept_3_5 11 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  76 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 10 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 76 219 (Polychromatic418967fa.accept_20_9_16_19_1_12984 9 76 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 76 219 (accept_3_5 8 76 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 76 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 76 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 76 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 6 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 76 219 (accept_3_5 5 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 76
  219 (Polychromatic418967fa.accept_7_4_6_2_1_451 4 76 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 76 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 3 76 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 76 219 (accept_3_5 2 76 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 76 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 76 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 76
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 75 219 (allA_succ_of_accept
  74 75 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 74 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 75 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 73 75 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 75 219 3 24 25 73 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 75 219
  (Polychromatic418967fa.accept_10_1_5_9_1_157 71 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 75 219 (Polychromatic418967fa.accept_17_2_7_15_1_5525 70 75 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 75 219 3 23 25 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 75 219 (Polychromatic418967fa.accept_13_3_10_11_1_1293
  68 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 75 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 67 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 75 219 3 22 25 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 65 75 219 (Polychromatic418967fa.accept_19_8_18_10_1_3360 65 75 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 75 219 (Polychromatic418967fa.accept_10_4_5_9_1_1231 64 75 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 75 219 3 21 25 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 75 219
  (Polychromatic418967fa.accept_19_5_18_10_1_4604 62 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 75 219 (Polychromatic418967fa.accept_10_1_5_9_1_157 61 75 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 75 219 3 20 25 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 75 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 59
  75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 75 219
  (Polychromatic418967fa.accept_21_16_12_9_1_2475 58 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 75 219 3 19 25 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 56 75 219 (Polychromatic418967fa.accept_10_6_5_9_1_1233 56 75 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 75 219 (Polychromatic418967fa.accept_13_3_10_11_1_1293 55 75
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 75 219 3 18 25 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 75 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 53 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 75 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 52 75 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 75 219 3 17 25 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 75 219
  (Polychromatic418967fa.accept_20_10_15_19_1_12983 50 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 75 219 (Polychromatic418967fa.accept_14_7_5_9_1_2911 49 75 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 75 219 3 16 25 73 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 75 219
  (Polychromatic418967fa.accept_13_8_10_11_1_2730 47 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 75 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 46 75 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 75 219 3 15 25 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 75 219 (Polychromatic418967fa.accept_10_4_5_9_1_1231
  44 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 75 219
  (Polychromatic418967fa.accept_13_4_10_11_1_1908 43 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 75 219 3 14 25 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 75 219 (Polychromatic418967fa.accept_10_1_5_9_1_157 41 75 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 75 219 (Polychromatic418967fa.accept_13_1_10_11_1_1280 40 75
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 75 219 3 13 25 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 75 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 38 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 75 219 (Polychromatic418967fa.accept_20_17_15_19_1_12975 37 75 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 75 219 3 12 25 73 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 75 219
  (Polychromatic418967fa.accept_14_7_5_9_1_2911 35 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 75 219 (Polychromatic418967fa.accept_10_4_5_9_1_1231 34 75 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 75 219 3 11 25 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 75 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 32
  75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 75 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 31 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 75 219 3 10 25 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 75 219 (Polychromatic418967fa.accept_13_3_10_11_1_1293 29 75 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 75 219 (Polychromatic418967fa.accept_13_2_10_11_1_1276 28 75
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 75 219 3 9 25 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 75 219
  (Polychromatic418967fa.accept_10_6_5_9_1_1233 26 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 75 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 25 75 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 75 219 3 8 25 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 75 219 (Polychromatic418967fa.accept_11_1_9_10_1_184 23 75 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 75 219
  (Polychromatic418967fa.accept_17_5_7_15_1_1230 22 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 75 219 3 7 25 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 75 219 (Polychromatic418967fa.accept_21_20_12_9_1_11514 20 75 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 75 219 (Polychromatic418967fa.accept_11_8_9_10_1_503 19 75 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 75 219 3 6 25 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 75 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 17 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 75 219 (Polychromatic418967fa.accept_10_6_5_9_1_1233 16 75 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 75 219 3 5 25 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 75 219 (Polychromatic418967fa.accept_10_4_5_9_1_1231 14 75 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 75 219
  (Polychromatic418967fa.accept_21_13_12_9_1_5323 13 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 75 219 3 4 25 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 75 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 11 75 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 75 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 10 75 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 75 219 3 3 25 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 75 219
  (Polychromatic418967fa.accept_11_8_9_10_1_503 8 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 75 219 (Polychromatic418967fa.accept_14_7_5_9_1_2911 7 75 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 75 219 3 2 25 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 75 219 (Polychromatic418967fa.accept_17_5_7_15_1_1230 5 75 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 75 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 4 75 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 75 219 3 1 25 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 75 219 (Polychromatic418967fa.accept_13_2_10_11_1_1276 2 75 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 75 219 (Polychromatic418967fa.accept_10_1_5_9_1_157 1 75 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 75
  219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 74 219 (allA_succ_of_accept
  73 74 219 (accept_3_4 73 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 74 219
  (Polychromatic418967fa.accept_13_7_9_11_1_705 72 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 74 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 74 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 74 219 (accept_3_4 70 74 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 74 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 74 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 68
  74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 74 219 (accept_3_4 67 74
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 74 219
  (Polychromatic418967fa.accept_12_6_2_3_1_354 66 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 74 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 65 74 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 74 219 (accept_3_4 64 74 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 74 219 (Polychromatic418967fa.accept_10_3_4_9_1_15 63 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 74 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 62
  74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 74 219 (accept_3_4 61 74
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 74 219
  (Polychromatic418967fa.accept_9_6_2_3_1_771 60 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 74 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 74 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 74 219 (accept_3_4 58 74 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 74 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 74 219
  (Polychromatic418967fa.accept_19_18_17_10_1_7444 56 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 74 219 (accept_3_4 55 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 74 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 54 74 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 74 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 74 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 74 219 (accept_3_4 52 74 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 74 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 51
  74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 74 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 50 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 74 219 (accept_3_4 49 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  74 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 48 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 74 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 74 219 (accept_3_4 46 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 74 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 74 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 74 219
  (Polychromatic418967fa.accept_9_8_2_3_1_447 44 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 74 219 (accept_3_4 43 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  74 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 42 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 74 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 74 219 (accept_3_4 40 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 74 219 (Polychromatic418967fa.accept_19_1_17_10_1_4689 39 74 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 74 219
  (Polychromatic418967fa.accept_10_8_4_9_1_1229 38 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 74 219 (accept_3_4 37 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  74 219 (Polychromatic418967fa.accept_15_6_14_9_1_1471 36 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 74 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 74 219 (accept_3_4 34 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 74 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 74 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 74 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 32 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 74 219 (accept_3_4 31 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  74 219 (Polychromatic418967fa.accept_12_6_2_3_1_354 30 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 74 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 74 219 (accept_3_4 28 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 74 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 27 74 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 74 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 26 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 74 219 (accept_3_4 25 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  74 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 24 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 74 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 74 219 (accept_3_4 22 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 74 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 74 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 74 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 20 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 74 219 (accept_3_4 19 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  74 219 (Polychromatic418967fa.accept_10_8_4_9_1_1229 18 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 74 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 74 219 (accept_3_4 16 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 74 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 74 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 74 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 14 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 74 219 (accept_3_4 13 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  74 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 12 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 74 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 74 219 (accept_3_4 10 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 74 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 74 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 74 219
  (Polychromatic418967fa.accept_9_8_2_3_1_447 8 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 74 219 (accept_3_4 7 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 74
  219 (Polychromatic418967fa.accept_7_6_4_2_1_236 6 74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 74 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 74 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 74 219 (accept_3_4 4 74 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 74 219 (Polychromatic418967fa.accept_10_3_4_9_1_15 3 74 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 74 219 (Polychromatic418967fa.accept_13_2_9_11_1_258 2
  74 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 74 219 (accept_3_4 1 74 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 74
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 73 219 (allA_succ_of_accept
  72 73 219 (Polychromatic418967fa.accept_20_12_13_19_1_8690 72 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 73 219 (accept_3_5 71 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 73 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 73 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 73 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 69 73 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 73 219 (accept_3_5 68 73 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 73 219 (Polychromatic418967fa.accept_9_4_1_3_1_190 67
  73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 73 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 66 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 73 219 (accept_3_5 65 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  73 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 73 219 (Polychromatic418967fa.accept_15_3_13_9_1_3196 63 73 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 73 219 (accept_3_5 62 73 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 73 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 61 73 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 73 219
  (Polychromatic418967fa.accept_9_6_1_3_1_191 60 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 73 219 (accept_3_5 59 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  73 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 73 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 57 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 73 219 (accept_3_5 56 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 73 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 55 73 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 73 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 54 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 73 219 (accept_3_5 53 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  73 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 73 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 51 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 73 219 (accept_3_5 50 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 73 219 (Polychromatic418967fa.accept_9_4_1_3_1_190 49 73 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 73 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 48 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 73 219 (accept_3_5 47 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  73 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 73 219 (Polychromatic418967fa.accept_12_9_1_3_1_350 45 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 73 219 (accept_3_5 44 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 73 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 43 73 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 73 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 42 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 73 219 (accept_3_5 41 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  73 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 73 219 (Polychromatic418967fa.accept_19_1_16_10_1_6026 39 73 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 73 219 (accept_3_5 38 73 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 73 219 (Polychromatic418967fa.accept_15_7_13_9_1_1466 37 73
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 73 219
  (Polychromatic418967fa.accept_7_1_3_2_1_13 36 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 73 219 (accept_3_5 35 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  73 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 73 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 33 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 73 219 (accept_3_5 32 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 73 219 (Polychromatic418967fa.accept_9_4_1_3_1_190 31 73 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 73 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 30 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 73 219 (accept_3_5 29 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  73 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 73 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 27 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 73 219 (accept_3_5 26 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 73 219 (Polychromatic418967fa.accept_9_7_1_3_1_443 25 73 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 73 219
  (Polychromatic418967fa.accept_9_6_1_3_1_191 24 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 73 219 (accept_3_5 23 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  73 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 73 219 (Polychromatic418967fa.accept_12_9_1_3_1_350 21 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 73 219 (accept_3_5 20 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 73 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 19 73 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 73 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 18 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 73 219 (accept_3_5 17 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  73 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 73 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 15 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 73 219 (accept_3_5 14 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 73 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 13 73 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 73 219
  (Polychromatic418967fa.accept_7_5_3_2_1_249 12 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 73 219 (accept_3_5 11 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  73 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 73 219 (Polychromatic418967fa.accept_12_9_1_3_1_350 9 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 73 219 (accept_3_5 8 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 73 219 (Polychromatic418967fa.accept_9_7_1_3_1_443 7 73 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 73 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 73 219 (accept_3_5 5 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 73
  219 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 73 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 73 219 (Polychromatic418967fa.accept_11_3_7_10_1_180 3 73 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 73 219 (accept_3_5 2 73 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 73 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 1 73 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 73
  219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 72 219 (allA_succ_of_accept 71
  72 219 (Polychromatic418967fa.accept_10_1_2_9_1_152 71 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 72 219 (Polychromatic418967fa.accept_13_5_7_11_1_3470 70 72 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 72 219 3 23 24 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 72 219
  (Polychromatic418967fa.accept_13_3_7_11_1_1904 68 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 72 219 (Polychromatic418967fa.accept_10_7_2_9_1_775 67 72 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 72 219 3 22 24 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 72 219 (Polychromatic418967fa.accept_15_5_12_9_1_2253
  65 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 72 219
  (Polychromatic418967fa.accept_13_12_7_11_1_1935 64 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 72 219 3 21 24 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 72 219 (Polychromatic418967fa.accept_17_11_4_15_1_3150 62 72 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 72 219 (Polychromatic418967fa.accept_10_1_2_9_1_152 61 72 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 72 219 3 20 24 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 72 219
  (Polychromatic418967fa.accept_15_14_12_9_1_3216 59 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 72 219 (Polychromatic418967fa.accept_27_4_18_3_1_12982 58 72 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 72 219 3 19 24 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 72 219 (Polychromatic418967fa.accept_13_4_7_11_1_1981
  56 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 72 219
  (Polychromatic418967fa.accept_13_3_7_11_1_1904 55 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 72 219 3 18 24 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 72 219 (Polychromatic418967fa.accept_13_1_7_11_1_702 53 72 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 72 219 (Polychromatic418967fa.accept_16_4_8_11_1_5961 52 72
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 72 219 3 17 24 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 72 219
  (Polychromatic418967fa.accept_15_5_12_9_1_2253 50 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 72 219 (Polychromatic418967fa.accept_11_5_6_10_1_1432 49 72 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 72 219 3 16 24 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 72 219 (Polychromatic418967fa.accept_10_7_2_9_1_775 47
  72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 72 219
  (Polychromatic418967fa.accept_14_4_2_9_1_2092 46 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 72 219 3 15 24 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 72 219 (Polychromatic418967fa.accept_13_5_7_11_1_3470 44 72 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 72 219 (Polychromatic418967fa.accept_13_4_7_11_1_1981 43 72
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 72 219 3 14 24 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 72 219
  (Polychromatic418967fa.accept_10_1_2_9_1_152 41 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 72 219 (Polychromatic418967fa.accept_13_1_7_11_1_702 40 72 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 72 219 3 13 24 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 72 219 (Polychromatic418967fa.accept_11_5_6_10_1_1432
  38 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 72 219
  (Polychromatic418967fa.accept_10_7_2_9_1_775 37 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 72 219 3 12 24 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 72 219 (Polychromatic418967fa.accept_13_9_7_11_1_1292 35 72 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 72 219 (Polychromatic418967fa.accept_15_4_12_9_1_773 34 72 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 72 219 3 11 24 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 72 219
  (Polychromatic418967fa.accept_14_4_2_9_1_2092 32 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 72 219 (Polychromatic418967fa.accept_10_1_2_9_1_152 31 72 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 72 219 3 10 24 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 72 219 (Polychromatic418967fa.accept_13_3_7_11_1_1904
  29 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 72 219
  (Polychromatic418967fa.accept_16_12_8_11_1_2695 28 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 72 219 3 9 24 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 72 219 (Polychromatic418967fa.accept_27_26_18_3_1_12981 26 72 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 72 219 (Polychromatic418967fa.accept_13_12_7_11_1_1935 25 72
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 72 219 3 8 24 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 72 219
  (Polychromatic418967fa.accept_19_4_15_10_1_4602 23 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 72 219 (Polychromatic418967fa.accept_13_9_7_11_1_1292 22 72 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 72 219 3 7 24 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 72 219 (Polychromatic418967fa.accept_15_5_12_9_1_2253 20 72 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 72 219
  (Polychromatic418967fa.accept_15_4_12_9_1_773 19 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 72 219 3 6 24 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 72 219 (Polychromatic418967fa.accept_10_7_2_9_1_775 17 72 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 72 219 (Polychromatic418967fa.accept_11_5_6_10_1_1432 16 72
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 72 219 3 5 24 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 72 219
  (Polychromatic418967fa.accept_13_1_7_11_1_702 14 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 72 219 (Polychromatic418967fa.accept_16_13_8_11_1_4785 13 72 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 72 219 3 4 24 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 72 219 (Polychromatic418967fa.accept_10_1_2_9_1_152 11 72 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 72 219
  (Polychromatic418967fa.accept_15_10_12_9_1_776 10 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 72 219 3 3 24 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 72 219 (Polychromatic418967fa.accept_27_8_18_3_1_12980 8 72 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 72 219 (Polychromatic418967fa.accept_10_7_2_9_1_775 7 72 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 72 219 3 2 24 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 72 219
  (Polychromatic418967fa.accept_11_5_6_10_1_1432 5 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 72 219 (Polychromatic418967fa.accept_13_4_7_11_1_1981 4 72 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 72 219 3 1 24 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 72 219 (Polychromatic418967fa.accept_17_2_4_15_1_5451 2 72 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 72 219
  (Polychromatic418967fa.accept_10_1_2_9_1_152 1 72 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 72 219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 71 219
  (allA_succ_of_accept 70 71 219 (accept_3_4 70 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69
  71 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 69 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 71 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 71 219 (accept_3_4 67 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 71 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 66 71 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 71 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 65 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 71 219 (accept_3_4 64 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63
  71 219 (Polychromatic418967fa.accept_16_15_7_11_1_3760 63 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 71 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 62 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 71 219 (accept_3_4 61 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 71 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 60 71 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 71 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 59 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 71 219 (accept_3_4 58 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  71 219 (Polychromatic418967fa.accept_12_9_11_3_1_772 57 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 71 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 71 219 (accept_3_4 55 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 71 219 (Polychromatic418967fa.accept_21_12_8_9_1_8447 54 71 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 71 219
  (Polychromatic418967fa.accept_16_5_7_11_1_2664 53 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 71 219 (accept_3_4 52 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  71 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 51 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 71 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 50 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 71 219 (accept_3_4 49 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 71 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 48 71 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 71 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 47 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 71 219 (accept_3_4 46 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  71 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 45 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 71 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 71 219 (accept_3_4 43 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 71 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 42 71 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 71 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 41 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 71 219 (accept_3_4 40 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  71 219 (Polychromatic418967fa.accept_11_6_5_10_1_2724 39 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 71 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 38 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 71 219 (accept_3_4 37 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 71 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 36 71 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 71 219
  (Polychromatic418967fa.accept_10_5_1_9_1_791 35 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 71 219 (accept_3_4 34 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  71 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 33 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 71 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 71 219 (accept_3_4 31 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 71 219 (Polychromatic418967fa.accept_13_4_6_11_1_2017 30 71 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 71 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 29 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 71 219 (accept_3_4 28 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  71 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 27 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 71 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 71 219 (accept_3_4 25 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 71 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 24 71 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 71 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 23 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 71 219 (accept_3_4 22 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  71 219 (Polychromatic418967fa.accept_12_9_11_3_1_772 21 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 71 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 71 219 (accept_3_4 19 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 71 219 (Polychromatic418967fa.accept_10_8_1_9_1_413 18 71 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 71 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 17 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 71 219 (accept_3_4 16 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  71 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 71 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 71 219 (accept_3_4 13 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 71 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 12 71 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 71 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 11 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 71 219 (accept_3_4 10 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  71 219 (Polychromatic418967fa.accept_12_9_11_3_1_772 9 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 71 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 71 219 (accept_3_4 7 71 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 71 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 6 71 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 71 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 5 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 71 219 (accept_3_4 4 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 71
  219 (Polychromatic418967fa.accept_7_3_1_2_1_247 3 71 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 71 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 71 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 71 219 (accept_3_4 1 71 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 71 219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 70 219
  (allA_succ_of_accept 69 70 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 70 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 70 219 (accept_3_5 68 70 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 70 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 70 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 70 219 (Polychromatic418967fa.accept_12_6_10_3_1_1313
  66 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 70 219 (accept_3_5 65
  70 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 70 219
  (Polychromatic418967fa.accept_9_1_7_3_1_41 64 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 70 219 (Polychromatic418967fa.accept_15_3_10_9_1_769 63 70 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 70 219 (accept_3_5 62 70 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 70 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 70 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 70 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 60
  70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 70 219 (accept_3_5 59 70
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 70 219 (Polychromatic418967fa.accept_9_4_7_3_1_43
  58 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 70 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 57 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 70 219 (accept_3_5 56 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  70 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 70 219 (Polychromatic418967fa.accept_12_6_10_3_1_1313 54 70 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 70 219 (accept_3_5 53 70 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 70 219 (Polychromatic418967fa.accept_16_4_6_11_1_3753 52 70
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 70 219
  (Polychromatic418967fa.accept_9_6_7_3_1_436 51 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 70 219 (accept_3_5 50 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  70 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 70 219 (Polychromatic418967fa.accept_15_3_10_9_1_769 48 70 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 70 219 (accept_3_5 47 70 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 70 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 46 70 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 70 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 45 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 70 219 (accept_3_5 44 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  70 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 70 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 42 70 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 70 219 (accept_3_5 41 70 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 70 219 (Polychromatic418967fa.accept_9_4_7_3_1_43 40 70 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 70 219
  (Polychromatic418967fa.accept_19_1_13_10_1_4663 39 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 70 219 (accept_3_5 38 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  70 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 70 219 (Polychromatic418967fa.accept_16_4_6_11_1_3753 36 70 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 70 219 (accept_3_5 35 70 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 70 219 (Polychromatic418967fa.accept_15_4_10_9_1_4298 34 70
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 70 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 33 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 70 219 (accept_3_5 32 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  70 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 70 219 (Polychromatic418967fa.accept_12_6_10_3_1_1313 30 70 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 70 219 (accept_3_5 29 70 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 70 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 28 70 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 70 219
  (Polychromatic418967fa.accept_11_5_4_10_1_524 27 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 70 219 (accept_3_5 26 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  70 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 70 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 24 70 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 70 219 (accept_3_5 23 70 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 70 219 (Polychromatic418967fa.accept_9_4_7_3_1_43 22 70 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 70 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 70 219 (accept_3_5 20 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  70 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 70 219 (Polychromatic418967fa.accept_12_6_10_3_1_1313 18 70 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 70 219 (accept_3_5 17 70 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 70 219 (Polychromatic418967fa.accept_11_5_4_10_1_524 16 70 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 70 219
  (Polychromatic418967fa.accept_9_6_7_3_1_436 15 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 70 219 (accept_3_5 14 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  70 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 70 219 (Polychromatic418967fa.accept_15_12_10_9_1_798 12 70 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 70 219 (accept_3_5 11 70 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 70 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 10 70 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 70 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 70 219 (accept_3_5 8 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 70
  219 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 70 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 6 70 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 70 219 (accept_3_5 5 70 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 70 219 (Polychromatic418967fa.accept_9_4_7_3_1_43 4 70 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 70 219 (Polychromatic418967fa.accept_13_3_5_11_1_716 3
  70 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 70 219 (accept_3_5 2 70 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 70 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 70
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 70
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 69 219 (allA_succ_of_accept 68 69
  219 (Polychromatic418967fa.accept_9_5_6_3_1_40 68 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 69 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 67 69 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 69 219 3 22 23 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 69 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 65
  69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 69 219
  (Polychromatic418967fa.accept_7_1_6_2_1_18 64 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 69 219 3 21 23 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 69 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 62 69 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 69 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 61 69 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 69 219 3 20 23 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 69 219
  (Polychromatic418967fa.accept_7_3_6_2_1_90 59 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 69 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 69 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 69 219 3 19 23 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 69 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 56
  69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 69 219
  (Polychromatic418967fa.accept_9_1_6_3_1_177 55 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 69 219 3 18 23 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 69 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 53 69 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 69 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 52 69 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 69 219 3 17 23 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 69 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 50 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 69 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 49 69 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 69 219 3 16 23 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 69 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 47
  69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 69 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 46 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 69 219 3 15 23 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 69 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 44 69 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 69 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 43 69 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 69 219 3 14 23 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 69 219
  (Polychromatic418967fa.accept_9_5_6_3_1_40 41 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 69 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 40 69 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 69 219 3 13 23 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 69 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 38
  69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 69 219
  (Polychromatic418967fa.accept_9_1_6_3_1_177 37 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 69 219 3 12 23 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 69 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 35 69 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 69 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 69 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 69 219 3 11 23 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 69 219
  (Polychromatic418967fa.accept_7_4_6_2_1_451 32 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 69 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 31 69 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 69 219 3 10 23 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 69 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 29
  69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 69 219
  (Polychromatic418967fa.accept_9_1_6_3_1_177 28 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 69 219 3 9 23 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 69 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 69 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 69 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 25 69 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 69 219 3 8 23 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 69 219
  (Polychromatic418967fa.accept_9_5_6_3_1_40 23 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 69 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 69 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 69 219 3 7 23 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 69 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 20 69 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 69 219
  (Polychromatic418967fa.accept_9_1_6_3_1_177 19 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 69 219 3 6 23 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 69 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 17 69 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 69 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 16 69 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 69 219 3 5 23 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 69 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 14 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 69 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 13 69 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 69 219 3 4 23 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 69 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 11 69 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 69 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 10 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 69 219 3 3 23 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 69 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 8 69 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 69 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 7 69 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 69 219 3 2 23 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 69 219
  (Polychromatic418967fa.accept_9_5_6_3_1_40 5 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 69 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 4 69 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 69 219 3 1 23 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 69 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 69 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 69 219
  (Polychromatic418967fa.accept_7_1_6_2_1_18 1 69 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 69 219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 68 219
  (allA_succ_of_accept 67 68 219 (accept_3_4 67 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66
  68 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 66 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 68 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 65 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 68 219 (accept_3_4 64 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 68 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 63 68 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 68 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 62 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 68 219 (accept_3_4 61 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60
  68 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 60 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 68 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 68 219 (accept_3_4 58 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 68 219 (Polychromatic418967fa.accept_10_7_8_9_1_785 57 68 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 68 219
  (Polychromatic418967fa.accept_9_2_5_3_1_37 56 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 68 219 (accept_3_4 55 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  68 219 (Polychromatic418967fa.accept_10_4_8_9_1_784 54 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 68 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 68 219 (accept_3_4 52 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 68 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 51 68 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 68 219
  (Polychromatic418967fa.accept_19_12_11_10_1_6024 50 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 68 219 (accept_3_4 49 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 68 219 (Polychromatic418967fa.accept_15_3_8_9_1_795 48 68 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 68 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 68 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 68 219 (accept_3_4 46 68 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 68 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 45
  68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 68 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 44 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 68 219 (accept_3_4 43 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  68 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 42 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 68 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 68 219 (accept_3_4 40 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 68 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 39 68 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 68 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 38 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 68 219 (accept_3_4 37 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  68 219 (Polychromatic418967fa.accept_13_10_3_11_1_1923 36 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 68 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 68 219 (accept_3_4 34 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 68 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 33 68 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 68 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 32 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 68 219 (accept_3_4 31 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  68 219 (Polychromatic418967fa.accept_12_6_8_3_1_82 30 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 68 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 68 219 (accept_3_4 28 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 68 219 (Polychromatic418967fa.accept_10_7_8_9_1_785 27 68 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 68 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 26 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 68 219 (accept_3_4 25 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  68 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 24 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 68 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 68 219 (accept_3_4 22 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 68 219 (Polychromatic418967fa.accept_10_1_8_9_1_787 21 68 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 68 219
  (Polychromatic418967fa.accept_9_2_5_3_1_37 20 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 68 219 (accept_3_4 19 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  68 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 18 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 68 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 68 219 (accept_3_4 16 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 68 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 15 68 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 68 219
  (Polychromatic418967fa.accept_10_4_8_9_1_784 14 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 68 219 (accept_3_4 13 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  68 219 (Polychromatic418967fa.accept_11_1_2_10_1_1426 12 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 68 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 68 219 (accept_3_4 10 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 68 219 (Polychromatic418967fa.accept_16_9_4_11_1_2661 9 68 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 68 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 8 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 68 219 (accept_3_4 7 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 68
  219 (Polychromatic418967fa.accept_9_6_5_3_1_205 6 68 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 68 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 68 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 68 219 (accept_3_4 4 68 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 68 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 3 68 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 68 219 (Polychromatic418967fa.accept_9_2_5_3_1_37 2 68
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 68 219 (accept_3_4 1 68 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 68
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 67 219 (allA_succ_of_accept 66 67
  219 (Polychromatic418967fa.accept_18_12_13_3_1_6427 66 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 67 219 (accept_3_5 65 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 67 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 67 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 67 219 (Polychromatic418967fa.accept_16_15_3_11_1_5997 63 67
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 67 219 (accept_3_5 62 67 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 67 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 61
  67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 67 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 60 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 67 219 (accept_3_5 59 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  67 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 58 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 67 219 (Polychromatic418967fa.accept_11_2_1_10_1_196 57 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 67 219 (accept_3_5 56 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 67 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 55 67 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 67 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 54 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 67 219 (accept_3_5 53 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  67 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 67 219 (Polychromatic418967fa.accept_9_6_4_3_1_203 51 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 67 219 (accept_3_5 50 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 67 219 (Polychromatic418967fa.accept_13_10_2_11_1_1920 49 67 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 67 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 48 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 67 219 (accept_3_5 47 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  67 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 67 219 (Polychromatic418967fa.accept_12_9_7_3_1_1309 45 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 67 219 (accept_3_5 44 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 67 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 43 67 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 67 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 42 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 67 219 (accept_3_5 41 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  67 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 67 219 (Polychromatic418967fa.accept_16_7_3_11_1_3682 39 67 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 67 219 (accept_3_5 38 67 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 67 219 (Polychromatic418967fa.accept_9_1_4_3_1_201 37 67 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 67 219
  (Polychromatic418967fa.accept_13_10_2_11_1_1920 36 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 67 219 (accept_3_5 35 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  67 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 67 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 33 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 67 219 (accept_3_5 32 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 67 219 (Polychromatic418967fa.accept_11_9_1_10_1_920 31 67 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 67 219
  (Polychromatic418967fa.accept_13_4_2_11_1_733 30 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 67 219 (accept_3_5 29 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  67 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 67 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 27 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 67 219 (accept_3_5 26 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 67 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 25 67 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 67 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 24 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 67 219 (accept_3_5 23 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  67 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 67 219 (Polychromatic418967fa.accept_12_9_7_3_1_1309 21 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 67 219 (accept_3_5 20 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 67 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 19 67 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 67 219
  (Polychromatic418967fa.accept_10_8_7_9_1_425 18 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 67 219 (accept_3_5 17 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  67 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 67 219 (Polychromatic418967fa.accept_9_6_4_3_1_203 15 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 67 219 (accept_3_5 14 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 67 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 13 67 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 67 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 12 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 67 219 (accept_3_5 11 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  67 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 67 219 (Polychromatic418967fa.accept_11_9_1_10_1_920 9 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 67 219 (accept_3_5 8 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 67 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 7 67 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 67 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 6 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 67 219 (accept_3_5 5 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 67
  219 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 67 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 67 219 (Polychromatic418967fa.accept_13_3_2_11_1_1999 3 67 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 67 219 (accept_3_5 2 67 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 67 219 (Polychromatic418967fa.accept_9_1_4_3_1_201 1 67 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 67
  219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 66 219 (allA_succ_of_accept 65 66
  219 (Polychromatic418967fa.accept_4_1_2_3_1_9 65 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 66 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 64 66 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 66 219 3 21 22 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 66 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 62
  66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 66 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 61 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 66 219 3 20 22 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 66 219 (Polychromatic418967fa.accept_13_7_1_11_1_732 59 66 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 66 219 (Polychromatic418967fa.accept_12_10_6_3_1_786 58 66 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 66 219 3 19 22 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 66 219
  (Polychromatic418967fa.accept_12_8_6_3_1_366 56 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 66 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 55 66 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 66 219 3 18 22 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 66 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 66
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 66 219
  (Polychromatic418967fa.accept_12_4_6_3_1_332 52 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 66 219 3 17 22 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 66 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 50 66 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 66 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 66 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 66 219 3 16 22 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 66 219
  (Polychromatic418967fa.accept_7_5_3_2_1_249 47 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 66 219 (Polychromatic418967fa.accept_12_10_6_3_1_786 46 66 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 66 219 3 15 22 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 66 219 (Polychromatic418967fa.accept_12_8_6_3_1_366 44
  66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 66 219
  (Polychromatic418967fa.accept_7_1_3_2_1_13 43 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 66 219 3 14 22 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 66 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 66 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 66 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 40 66 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 66 219 3 13 22 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 66 219
  (Polychromatic418967fa.accept_12_2_6_3_1_331 38 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 66 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 66 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 66 219 3 12 22 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 66 219 (Polychromatic418967fa.accept_10_5_6_9_1_2235
  35 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 66 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 34 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 66 219 3 11 22 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 66 219 (Polychromatic418967fa.accept_12_8_6_3_1_366 32 66 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 66 219 (Polychromatic418967fa.accept_15_1_6_9_1_254 31 66 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 66 219 3 10 22 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 66 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 29 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 66 219 (Polychromatic418967fa.accept_12_4_6_3_1_332 28 66 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 66 219 3 9 22 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 66 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 26 66 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 66 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 25 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 66 219 3 8 22 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 66 219 (Polychromatic418967fa.accept_10_3_6_9_1_779 23 66 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 66 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 22 66 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 66 219 3 7 22 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 66 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 20 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 66 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 19 66 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 66 219 3 6 22 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 66 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 66 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 66 219
  (Polychromatic418967fa.accept_12_4_6_3_1_332 16 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 66 219 3 5 22 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 66 219 (Polychromatic418967fa.accept_12_2_6_3_1_331 14 66 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 66 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 66 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 66 219 3 4 22 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 66 219
  (Polychromatic418967fa.accept_15_11_6_9_1_3236 11 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 66 219 (Polychromatic418967fa.accept_12_10_6_3_1_786 10 66 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 66 219 3 3 22 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 66 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 8 66 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 66 219
  (Polychromatic418967fa.accept_13_7_1_11_1_732 7 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 66 219 3 2 22 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 66 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 66 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 66 219 (Polychromatic418967fa.accept_12_4_6_3_1_332 4 66 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 66 219 3 1 22 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 66 219
  (Polychromatic418967fa.accept_12_2_6_3_1_331 2 66 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 66 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 66 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 66 219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 65 219 (allA_succ_of_accept 64 65 219 (accept_3_4 64 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 65 219 (Polychromatic418967fa.accept_15_3_5_9_1_764 63 65 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 65 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 62 65 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 65 219 (accept_3_4 61 65 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 65 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 60
  65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 65 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 59 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 65 219 (accept_3_4 58 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  65 219 (Polychromatic418967fa.accept_12_9_5_3_1_782 57 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 65 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 65 219 (accept_3_4 55 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 65 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 65 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 65 219
  (Polychromatic418967fa.accept_9_8_2_3_1_447 53 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 65 219 (accept_3_4 52 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  65 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 51 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 65 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 50 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 65 219 (accept_3_4 49 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 65 219 (Polychromatic418967fa.accept_15_3_5_9_1_764 48 65 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 65 219
  (Polychromatic418967fa.accept_16_15_1_11_1_3747 47 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 65 219 (accept_3_4 46 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  65 219 (Polychromatic418967fa.accept_12_9_5_3_1_782 45 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 65 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 65 219 (accept_3_4 43 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 65 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 65 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 65 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 41 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 65 219 (accept_3_4 40 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  65 219 (Polychromatic418967fa.accept_23_16_19_12_1_12979 39 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 65 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 65 219 (accept_3_4 37 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 65 219 (Polychromatic418967fa.accept_10_6_5_9_1_1233 36 65 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 65 219
  (Polychromatic418967fa.accept_9_8_2_3_1_447 35 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 65 219 (accept_3_4 34 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  65 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 33 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 65 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 65 219 (accept_3_4 31 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 65 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 65 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 65 219
  (Polychromatic418967fa.accept_15_14_5_9_1_2284 29 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 65 219 (accept_3_4 28 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  65 219 (Polychromatic418967fa.accept_15_12_5_9_1_3234 27 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 65 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 65 219 (accept_3_4 25 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 65 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 24 65 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 65 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 23 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 65 219 (accept_3_4 22 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  65 219 (Polychromatic418967fa.accept_10_1_5_9_1_157 21 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 65 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 65 219 (accept_3_4 19 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 65 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 65 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 65 219
  (Polychromatic418967fa.accept_9_8_2_3_1_447 17 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 65 219 (accept_3_4 16 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  65 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 65 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 65 219 (accept_3_4 13 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 65 219 (Polychromatic418967fa.accept_15_12_5_9_1_3234 12 65 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 65 219
  (Polychromatic418967fa.accept_10_1_5_9_1_157 11 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 65 219 (accept_3_4 10 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  65 219 (Polychromatic418967fa.accept_12_9_5_3_1_782 9 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 65 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 65 219 (accept_3_4 7 65 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 65 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 65 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 65 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 5 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 65 219 (accept_3_4 4 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 65
  219 (Polychromatic418967fa.accept_15_3_5_9_1_764 3 65 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 65 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 65 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 65 219 (accept_3_4 1 65 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 65 219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 64 219
  (allA_succ_of_accept 63 64 219 (Polychromatic418967fa.accept_10_3_4_9_1_15 63 64 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 64 219 (accept_3_5 62 64 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 64 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 64 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 60
  64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 64 219 (accept_3_5 59 64
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 64 219
  (Polychromatic418967fa.accept_9_4_1_3_1_190 58 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 64 219 (Polychromatic418967fa.accept_14_1_8_9_1_1312 57 64 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 64 219 (accept_3_5 56 64 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 64 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 64 219 (Polychromatic418967fa.accept_12_6_4_3_1_361
  54 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 64 219 (accept_3_5 53
  64 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 64 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 52 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 64 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 51 64 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 64 219 (accept_3_5 50 64 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 64 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 64 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 48
  64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 64 219 (accept_3_5 47 64
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 64 219
  (Polychromatic418967fa.accept_13_7_12_11_1_1911 46 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 64 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 45 64 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 64 219 (accept_3_5 44 64 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 64 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 64 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 42
  64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 64 219 (accept_3_5 41 64
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 64 219
  (Polychromatic418967fa.accept_9_4_1_3_1_190 40 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 64 219 (Polychromatic418967fa.accept_17_5_13_15_1_5464 39 64 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 64 219 (accept_3_5 38 64 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 64 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 64 219
  (Polychromatic418967fa.accept_13_10_12_11_1_731 36 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 64 219 (accept_3_5 35 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  64 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 34 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 64 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 33 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 64 219 (accept_3_5 32 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 64 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 64 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 64 219
  (Polychromatic418967fa.accept_11_8_9_10_1_503 30 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 64 219 (accept_3_5 29 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  64 219 (Polychromatic418967fa.accept_10_8_4_9_1_1229 28 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 64 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 27 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 64 219 (accept_3_5 26 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 64 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 64 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 64 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 24 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 64 219 (accept_3_5 23 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  64 219 (Polychromatic418967fa.accept_9_4_1_3_1_190 22 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 64 219 (Polychromatic418967fa.accept_15_6_4_9_1_1438 21 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 64 219 (accept_3_5 20 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 64 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 64 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 64 219
  (Polychromatic418967fa.accept_10_8_4_9_1_1229 18 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 64 219 (accept_3_5 17 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  64 219 (Polychromatic418967fa.accept_9_7_1_3_1_443 16 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 64 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 15 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 64 219 (accept_3_5 14 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 64 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 64 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 64 219
  (Polychromatic418967fa.accept_11_1_9_10_1_184 12 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 64 219 (accept_3_5 11 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  64 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 10 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 64 219 (Polychromatic418967fa.accept_19_9_7_10_1_1170 9 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 64 219 (accept_3_5 8 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 64 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 64 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 64 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 6 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 64 219 (accept_3_5 5 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 64
  219 (Polychromatic418967fa.accept_9_4_1_3_1_190 4 64 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 64 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 3 64 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 64 219 (accept_3_5 2 64 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 64 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 64 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 64
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 63 219 (allA_succ_of_accept 62 63 219
  (Polychromatic418967fa.accept_18_8_9_3_1_2645 62 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 63 219 (Polychromatic418967fa.accept_14_5_7_9_1_3828 61 63 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 63 219 3 20 21 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 63 219 (Polychromatic418967fa.accept_19_2_6_10_1_3364
  59 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 63 219
  (Polychromatic418967fa.accept_14_2_7_9_1_2937 58 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 63 219 3 19 21 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 56 63 219 (Polychromatic418967fa.accept_10_6_3_9_1_1207 56 63 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 63 219 (Polychromatic418967fa.accept_15_10_3_9_1_3285 55 63
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 63 219 3 18 21 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 63 219
  (Polychromatic418967fa.accept_11_9_8_10_1_934 53 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 63 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 52 63 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 63 219 3 17 21 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 63 219 (Polychromatic418967fa.accept_15_5_3_9_1_283 50
  63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 63 219
  (Polychromatic418967fa.accept_16_1_15_11_1_356 49 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 63 219 3 16 21 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 63 219 (Polychromatic418967fa.accept_14_5_7_9_1_3828 47 63 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 63 219 (Polychromatic418967fa.accept_10_6_3_9_1_1207 46 63 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 63 219 3 15 21 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 63 219
  (Polychromatic418967fa.accept_8_4_7_3_1_144 44 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 63 219 (Polychromatic418967fa.accept_15_13_3_9_1_1482 43 63 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 63 219 3 14 21 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 63 219
  (Polychromatic418967fa.accept_23_18_17_12_1_6323 41 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 63 219 (Polychromatic418967fa.accept_14_12_7_9_1_726 40 63 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 63 219 3 13 21 73 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 63 219
  (Polychromatic418967fa.accept_15_8_3_9_1_4220 38 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 63 219 (Polychromatic418967fa.accept_17_3_12_15_1_1203 37 63 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 63 219 3 12 21 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 63 219 (Polychromatic418967fa.accept_15_5_3_9_1_283 35
  63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 63 219
  (Polychromatic418967fa.accept_10_4_3_9_1_1262 34 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 63 219 3 11 21 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 63 219 (Polychromatic418967fa.accept_18_14_9_3_1_6421 32 63 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 63 219 (Polychromatic418967fa.accept_11_9_8_10_1_934 31 63 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 63 219 3 10 21 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 63 219
  (Polychromatic418967fa.accept_20_9_3_19_1_10094 29 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 63 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 28 63 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 63 219 3 9 21 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 63 219 (Polychromatic418967fa.accept_10_6_3_9_1_1207 26 63 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 63 219
  (Polychromatic418967fa.accept_15_10_3_9_1_3285 25 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 63 219 3 8 21 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 63 219 (Polychromatic418967fa.accept_15_8_3_9_1_4220 23 63 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 63 219 (Polychromatic418967fa.accept_20_2_3_19_1_8730 22 63
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 63 219 3 7 21 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 63 219
  (Polychromatic418967fa.accept_8_4_7_3_1_144 20 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 63 219 (Polychromatic418967fa.accept_14_5_7_9_1_3828 19 63 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 63 219 3 6 21 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 63 219 (Polychromatic418967fa.accept_16_1_15_11_1_356 17 63 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 63 219
  (Polychromatic418967fa.accept_10_6_3_9_1_1207 16 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 63 219 3 5 21 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 63 219 (Polychromatic418967fa.accept_10_4_3_9_1_1262 14 63 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 63 219 (Polychromatic418967fa.accept_15_13_3_9_1_1482 13 63
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 63 219 3 4 21 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 63 219
  (Polychromatic418967fa.accept_22_11_19_21_1_11438 11 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 63 219 (Polychromatic418967fa.accept_15_10_3_9_1_3285 10 63 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 63 219 3 3 21 73 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 63 219
  (Polychromatic418967fa.accept_15_8_3_9_1_4220 8 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 63 219 (Polychromatic418967fa.accept_16_7_15_11_1_951 7 63 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 63 219 3 2 21 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 63 219 (Polychromatic418967fa.accept_14_5_7_9_1_3828 5 63 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 63 219
  (Polychromatic418967fa.accept_8_4_7_3_1_144 4 63 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 63 219 3 1 21 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 63 219 (Polychromatic418967fa.accept_14_2_7_9_1_2937 2 63 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 63 219 (Polychromatic418967fa.accept_16_1_15_11_1_356 1 63 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 63
  219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 62 219 (allA_succ_of_accept 61 62 219
  (accept_3_4 61 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 62 219
  (Polychromatic418967fa.accept_7_4_6_2_1_451 60 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 62 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 62 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 62 219 (accept_3_4 58 62 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 62 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 62 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 62 219 (Polychromatic418967fa.accept_9_2_8_3_1_181 56
  62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 62 219 (accept_3_4 55 62
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 62 219
  (Polychromatic418967fa.accept_12_6_2_3_1_354 54 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 62 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 62 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 62 219 (accept_3_4 52 62 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 62 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 51 62 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 62 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 50
  62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 62 219 (accept_3_4 49 62
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 62 219
  (Polychromatic418967fa.accept_18_12_8_3_1_1627 48 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 62 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 62 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 62 219 (accept_3_4 46 62 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 62 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 62 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 62 219 (Polychromatic418967fa.accept_20_4_2_19_1_7142
  44 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 62 219 (accept_3_4 43
  62 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 62 219
  (Polychromatic418967fa.accept_9_6_8_3_1_183 42 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 62 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 62 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 62 219 (accept_3_4 40 62 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 62 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 39 62 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 62 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 38
  62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 62 219 (accept_3_4 37 62
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 62 219 (Polychromatic418967fa.accept_7_1_6_2_1_18
  36 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 62 219
  (Polychromatic418967fa.accept_6_5_2_3_1_81 35 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 62 219 (accept_3_4 34 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  62 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 62 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 32 62 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 62 219 (accept_3_4 31 62 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 62 219 (Polychromatic418967fa.accept_12_6_2_3_1_354 30 62 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 62 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 29 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 62 219 (accept_3_4 28 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  62 219 (Polychromatic418967fa.accept_10_7_2_9_1_775 27 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 62 219 (Polychromatic418967fa.accept_15_11_2_9_1_1480 26 62 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 62 219 (accept_3_4 25 62 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 62 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 24 62 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 62 219
  (Polychromatic418967fa.accept_6_5_2_3_1_81 23 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 62 219 (accept_3_4 22 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  62 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 62 219 (Polychromatic418967fa.accept_9_2_8_3_1_181 20 62 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 62 219 (accept_3_4 19 62 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 62 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 18 62 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 62 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 17 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 62 219 (accept_3_4 16 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  62 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 15 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 62 219 (Polychromatic418967fa.accept_9_5_8_3_1_437 14 62 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 62 219 (accept_3_4 13 62 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 62 219 (Polychromatic418967fa.accept_13_12_10_11_1_1279 12 62 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 62 219
  (Polychromatic418967fa.accept_6_5_2_3_1_81 11 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 62 219 (accept_3_4 10 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  62 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 62 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 8 62 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 62 219 (accept_3_4 7 62 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 62 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 6 62 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 62 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 62
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 62 219 (accept_3_4 4 62 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 62 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 3 62
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 62 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 2 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 62 219 (accept_3_4 1 62 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 62
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 61 219 (allA_succ_of_accept 60 61 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 60 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 61 219 (accept_3_5 59 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  61 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 61 219 (Polychromatic418967fa.accept_12_9_1_3_1_350 57 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 61 219 (accept_3_5 56 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 61 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 55 61 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 61 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 54 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 61 219 (accept_3_5 53 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  61 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 61 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 51 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 61 219 (accept_3_5 50 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 61 219 (Polychromatic418967fa.accept_9_4_7_3_1_43 49 61 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 61 219
  (Polychromatic418967fa.accept_10_8_1_9_1_413 48 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 61 219 (accept_3_5 47 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  61 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 61 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 45 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 61 219 (accept_3_5 44 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 61 219 (Polychromatic418967fa.accept_23_20_15_12_1_6321 43 61 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 61 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 42 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 61 219 (accept_3_5 41 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  61 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 61 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 39 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 61 219 (accept_3_5 38 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 61 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 37 61 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 61 219
  (Polychromatic418967fa.accept_15_6_1_9_1_1476 36 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 61 219 (accept_3_5 35 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  61 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 61 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 33 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 61 219 (accept_3_5 32 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 61 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 31 61 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 61 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 30 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 61 219 (accept_3_5 29 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  61 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 61 219 (Polychromatic418967fa.accept_11_5_6_10_1_1432 27 61 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 61 219 (accept_3_5 26 61 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 61 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 25 61 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 61 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 24 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 61 219 (accept_3_5 23 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  61 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 61 219 (Polychromatic418967fa.accept_12_9_1_3_1_350 21 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 61 219 (accept_3_5 20 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 61 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 19 61 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 61 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 18 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 61 219 (accept_3_5 17 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  61 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 61 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 15 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 61 219 (accept_3_5 14 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 61 219 (Polychromatic418967fa.accept_9_4_7_3_1_43 13 61 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 61 219
  (Polychromatic418967fa.accept_10_2_1_9_1_1248 12 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 61 219 (accept_3_5 11 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  61 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 61 219 (Polychromatic418967fa.accept_12_9_1_3_1_350 9 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 61 219 (accept_3_5 8 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 61 219 (Polychromatic418967fa.accept_13_7_9_11_1_705 7 61 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 61 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 61 219 (accept_3_5 5 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 61
  219 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 61 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 61 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 3 61 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 61 219 (accept_3_5 2 61 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 61 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 1 61 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 61 219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 60 219 (allA_succ_of_accept 59 60 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 59 60 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 60 219
  (Polychromatic418967fa.accept_9_4_6_3_1_179 58 60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 60 219 3 19 20 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 56 60 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 56 60 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 60 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 55 60 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 60 219 3 18 20 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 60 219
  (Polychromatic418967fa.accept_9_8_6_3_1_457 53 60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 60 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 52 60 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 60 219 3 17 20 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 60 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 50
  60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 60 219
  (Polychromatic418967fa.accept_9_4_6_3_1_179 49 60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 60 219 3 16 20 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 60 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 47 60 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 60 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 46 60 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 60 219 3 15 20 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 60 219
  (Polychromatic418967fa.accept_9_8_6_3_1_457 44 60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 60 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 43 60 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 60 219 3 14 20 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 60 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 41
  60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 60 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 40 60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 60 219 3 13 20 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 60 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 38 60 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 60 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 37 60 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 60 219 3 12 20 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 60 219
  (Polychromatic418967fa.accept_9_8_6_3_1_457 35 60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 60 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 34 60 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 60 219 3 11 20 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 60 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 32
  60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 60 219
  (Polychromatic418967fa.accept_8_7_4_3_1_156 31 60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 60 219 3 10 20 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 60 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 29 60 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 60 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 28 60 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 60 219 3 9 20 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 60 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 26 60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 60 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 25 60 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 60 219 3 8 20 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 60 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 23 60 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 60 219
  (Polychromatic418967fa.accept_9_4_6_3_1_179 22 60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 60 219 3 7 20 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 60 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 20 60 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 60 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 19 60 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 60 219 3 6 20 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 60 219
  (Polychromatic418967fa.accept_9_8_6_3_1_457 17 60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 60 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 16 60 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 60 219 3 5 20 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 60 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 14 60 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 60 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 13 60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 60 219 3 4 20 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 60 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 11 60 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 60 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 10 60 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 60 219 3 3 20 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 60 219
  (Polychromatic418967fa.accept_9_8_6_3_1_457 8 60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 60 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 7 60 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 60 219 3 2 20 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 60 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 5 60 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 60 219
  (Polychromatic418967fa.accept_9_4_6_3_1_179 4 60 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 60 219 3 1 20 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 60 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 2 60 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 60 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 1 60 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 60
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 59 219 (allA_succ_of_accept 58 59 219
  (accept_3_4 58 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 59 219
  (Polychromatic418967fa.accept_7_1_3_2_1_13 57 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 59 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 59 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 59 219 (accept_3_4 55 59 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 59 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 54 59 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 59 219 (Polychromatic418967fa.accept_9_8_5_3_1_777 53
  59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 59 219 (accept_3_4 52 59
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 59 219
  (Polychromatic418967fa.accept_9_6_5_3_1_205 51 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 59 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 50 59 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 59 219 (accept_3_4 49 59 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 59 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 48 59 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 59 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 47
  59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 59 219 (accept_3_4 46 59
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 59 219
  (Polychromatic418967fa.accept_12_9_11_3_1_772 45 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 59 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 59 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 59 219 (accept_3_4 43 59 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 59 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 42 59 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 59 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 41
  59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 59 219 (accept_3_4 40 59
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 59 219
  (Polychromatic418967fa.accept_21_18_17_9_1_6897 39 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 59 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 38 59 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 59 219 (accept_3_4 37 59 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 59 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 36 59 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 59 219 (Polychromatic418967fa.accept_9_8_5_3_1_777 35
  59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 59 219 (accept_3_4 34 59
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 59 219
  (Polychromatic418967fa.accept_7_5_3_2_1_249 33 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 59 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 59 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 59 219 (accept_3_4 31 59 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 59 219 (Polychromatic418967fa.accept_13_4_7_11_1_1981 30 59 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 59 219
  (Polychromatic418967fa.accept_7_1_3_2_1_13 29 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 59 219 (accept_3_4 28 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  59 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 27 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 59 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 59 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 59 219 (accept_3_4 25 59 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 59 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 24 59 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 59 219
  (Polychromatic418967fa.accept_15_8_14_9_1_4216 23 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 59 219 (accept_3_4 22 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  59 219 (Polychromatic418967fa.accept_12_9_11_3_1_772 21 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 59 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 59 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 59 219 (accept_3_4 19 59 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 59 219 (Polychromatic418967fa.accept_13_5_7_11_1_3470 18 59 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 59 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 17 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 59 219 (accept_3_4 16 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  59 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 15 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 59 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 59 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 59 219 (accept_3_4 13 59 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 59 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 12 59 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 59 219
  (Polychromatic418967fa.accept_9_2_5_3_1_37 11 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 59 219 (accept_3_4 10 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  59 219 (Polychromatic418967fa.accept_12_9_11_3_1_772 9 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 59 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 59 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 59 219 (accept_3_4 7 59 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 59 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 6 59 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 59 219
  (Polychromatic418967fa.accept_7_5_3_2_1_249 5 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 59 219 (accept_3_4 4 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 59
  219 (Polychromatic418967fa.accept_13_3_7_11_1_1904 3 59 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 59 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 59 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 59 219 (accept_3_4 1 59 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 59 219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 58 219
  (allA_succ_of_accept 57 58 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 58 219 (accept_3_5 56 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 58 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 58 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 58 219 (Polychromatic418967fa.accept_10_4_8_9_1_784
  54 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 58 219 (accept_3_5 53
  58 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 58 219
  (Polychromatic418967fa.accept_9_7_4_3_1_204 52 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 58 219 (Polychromatic418967fa.accept_9_6_4_3_1_203 51 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 58 219 (accept_3_5 50 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 58 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 58 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 58 219 (Polychromatic418967fa.accept_15_3_13_9_1_3196
  48 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 58 219 (accept_3_5 47
  58 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 58 219
  (Polychromatic418967fa.accept_9_1_4_3_1_201 46 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 58 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 58 219 (accept_3_5 44 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 58 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 58 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 58 219 (Polychromatic418967fa.accept_9_6_4_3_1_203 42
  58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 58 219 (accept_3_5 41 58
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 58 219
  (Polychromatic418967fa.accept_11_7_3_10_1_1461 40 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 58 219 (Polychromatic418967fa.accept_14_11_2_9_1_5873 39 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 58 219 (accept_3_5 38 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 58 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 58 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 58 219 (Polychromatic418967fa.accept_17_2_7_15_1_5525
  36 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 58 219 (accept_3_5 35
  58 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 58 219
  (Polychromatic418967fa.accept_9_7_4_3_1_204 34 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 58 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 58 219 (accept_3_5 32 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 58 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 58 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 58 219 (Polychromatic418967fa.accept_12_6_10_3_1_1313
  30 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 58 219 (accept_3_5 29
  58 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 58 219
  (Polychromatic418967fa.accept_9_1_4_3_1_201 28 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 58 219 (Polychromatic418967fa.accept_10_7_8_9_1_785 27 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 58 219 (accept_3_5 26 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 58 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 58 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 58 219 (Polychromatic418967fa.accept_9_6_4_3_1_203 24
  58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 58 219 (accept_3_5 23 58
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 58 219
  (Polychromatic418967fa.accept_15_7_13_9_1_1466 22 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 58 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 58 219 (accept_3_5 20 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 58 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 58 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 58 219 (Polychromatic418967fa.accept_11_7_3_10_1_1461
  18 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 58 219 (accept_3_5 17
  58 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 58 219
  (Polychromatic418967fa.accept_9_7_4_3_1_204 16 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 58 219 (Polychromatic418967fa.accept_9_6_4_3_1_203 15 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 58 219 (accept_3_5 14 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 58 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 58 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 58 219
  (Polychromatic418967fa.accept_16_12_10_11_1_2667 12 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 58 219 (accept_3_5 11 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 58 219 (Polychromatic418967fa.accept_9_1_4_3_1_201 10 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 58 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 58 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 58 219 (accept_3_5 8 58 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 58 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 58
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 58 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 6 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 58 219 (accept_3_5 5 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 58
  219 (Polychromatic418967fa.accept_10_4_8_9_1_784 4 58 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 58 219 (Polychromatic418967fa.accept_15_3_13_9_1_3196 3 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 58 219 (accept_3_5 2 58 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 58 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 58 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 58 219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 57 219 (allA_succ_of_accept 56 57 219 (Polychromatic418967fa.accept_11_1_2_10_1_1426 56 57 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 57 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 55 57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 57 219 3 18 19 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 57 219 (Polychromatic418967fa.accept_12_5_9_3_1_85 53 57 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 57 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 52 57 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 57 219 3 17 19 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 57 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 50 57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 57 219 (Polychromatic418967fa.accept_12_1_9_3_1_370 49 57 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 57 219 3 16 19 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 57 219 (Polychromatic418967fa.accept_12_11_9_3_1_792
  47 57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 57 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 46 57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 57 219 3 15 19 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 57 219 (Polychromatic418967fa.accept_15_14_12_9_1_3216 44 57 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 57 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 43 57 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 57 219 3 14 19 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 57 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 41 57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 57 219 (Polychromatic418967fa.accept_15_10_12_9_1_776 40 57 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 57 219 3 13 19 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 57 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 38
  57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 57 219
  (Polychromatic418967fa.accept_12_1_9_3_1_370 37 57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 57 219 3 12 19 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 57 219 (Polychromatic418967fa.accept_12_11_9_3_1_792 35 57 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 57 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 57 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 57 219 3 11 19 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 57 219
  (Polychromatic418967fa.accept_10_2_7_9_1_783 32 57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 57 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 31 57 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 57 219 3 10 19 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 57 219 (Polychromatic418967fa.accept_12_5_9_3_1_85 29
  57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 57 219
  (Polychromatic418967fa.accept_10_8_7_9_1_425 28 57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 57 219 3 9 19 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 57 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 57 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 57 219 (Polychromatic418967fa.accept_12_1_9_3_1_370 25 57 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 57 219 3 8 19 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 57 219
  (Polychromatic418967fa.accept_11_1_2_10_1_1426 23 57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 57 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 57 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 57 219 3 7 19 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 57 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 20 57 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 57 219
  (Polychromatic418967fa.accept_12_7_9_3_1_767 19 57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 57 219 3 6 19 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 57 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 17 57 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 57 219 (Polychromatic418967fa.accept_13_3_5_11_1_716 16 57 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 57 219 3 5 19 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 57 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 14 57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 57 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 13 57 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 57 219 3 4 19 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 57 219 (Polychromatic418967fa.accept_12_11_9_3_1_792 11 57 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 57 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 10 57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 57 219 3 3 19 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 57 219 (Polychromatic418967fa.accept_10_8_7_9_1_425 8 57 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 57 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 7 57 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 57 219 3 2 19 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 57 219
  (Polychromatic418967fa.accept_12_5_9_3_1_85 5 57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 57 219 (Polychromatic418967fa.accept_15_4_12_9_1_773 4 57 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 57 219 3 1 19 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 57 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 57 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 57 219
  (Polychromatic418967fa.accept_11_1_2_10_1_1426 1 57 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 57 219))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 56 219 (allA_succ_of_accept 55 56
  219 (accept_3_4 55 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 56 219
  (Polychromatic418967fa.accept_12_6_8_3_1_82 54 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 56 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 56 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 56 219 (accept_3_4 52 56 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 56 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 51 56 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 56 219 (Polychromatic418967fa.accept_9_5_2_3_1_194 50
  56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 56 219 (accept_3_4 49 56
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 56 219
  (Polychromatic418967fa.accept_18_12_2_3_1_6414 48 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 56 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 56 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 56 219 (accept_3_4 46 56 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 56 219 (Polychromatic418967fa.accept_10_5_6_9_1_2235 45 56 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 56 219 (Polychromatic418967fa.accept_9_8_2_3_1_447 44
  56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 56 219 (accept_3_4 43 56
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 56 219
  (Polychromatic418967fa.accept_9_6_2_3_1_771 42 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 56 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 56 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 56 219 (accept_3_4 40 56 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 56 219 (Polychromatic418967fa.accept_21_18_14_9_1_5351 39 56 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 56 219
  (Polychromatic418967fa.accept_13_12_4_11_1_1925 38 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 56 219 (accept_3_4 37 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  56 219 (Polychromatic418967fa.accept_13_10_4_11_1_1969 36 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 56 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 56 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 56 219 (accept_3_4 34 56 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 56 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 33 56 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 56 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 32 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 56 219 (accept_3_4 31 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  56 219 (Polychromatic418967fa.accept_12_6_8_3_1_82 30 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 56 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 56 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 56 219 (accept_3_4 28 56 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 56 219 (Polychromatic418967fa.accept_17_10_5_15_1_4332 27 56 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 56 219
  (Polychromatic418967fa.accept_9_8_2_3_1_447 26 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 56 219 (accept_3_4 25 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  56 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 24 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 56 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 56 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 56 219 (accept_3_4 22 56 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 56 219 (Polychromatic418967fa.accept_13_8_4_11_1_3469 21 56 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 56 219
  (Polychromatic418967fa.accept_11_9_1_10_1_920 20 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 56 219 (accept_3_4 19 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  56 219 (Polychromatic418967fa.accept_12_6_8_3_1_82 18 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 56 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 56 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 56 219 (accept_3_4 16 56 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 56 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 56 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 56 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 14 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 56 219 (accept_3_4 13 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  56 219 (Polychromatic418967fa.accept_13_12_4_11_1_1925 12 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 56 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 56 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 56 219 (accept_3_4 10 56 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 56 219 (Polychromatic418967fa.accept_11_9_1_10_1_920 9 56 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 56 219
  (Polychromatic418967fa.accept_9_8_2_3_1_447 8 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 56 219 (accept_3_4 7 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 56
  219 (Polychromatic418967fa.accept_9_6_2_3_1_771 6 56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 56 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 56 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 56 219 (accept_3_4 4 56 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 56 219 (Polychromatic418967fa.accept_10_3_6_9_1_779 3 56 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 56 219 (Polychromatic418967fa.accept_11_2_1_10_1_196 2
  56 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 56 219 (accept_3_4 1 56 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 56 219))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 55 219 (allA_succ_of_accept 54 55 219 (Polychromatic418967fa.accept_10_4_5_9_1_1231 54 55 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 55 219 (accept_3_5 53 55 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 55 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 55 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 55 219
  (Polychromatic418967fa.accept_9_6_1_3_1_191 51 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 55 219 (accept_3_5 50 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  55 219 (Polychromatic418967fa.accept_9_4_1_3_1_190 49 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 55 219 (Polychromatic418967fa.accept_15_3_10_9_1_769 48 55 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 55 219 (accept_3_5 47 55 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 55 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 55 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 55 219
  (Polychromatic418967fa.accept_7_3_6_2_1_90 45 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 55 219 (accept_3_5 44 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  55 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 43 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 55 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 42 55 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 55 219 (accept_3_5 41 55 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 55 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 55 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 55 219
  (Polychromatic418967fa.accept_7_4_6_2_1_451 39 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 55 219 (accept_3_5 38 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  55 219 (Polychromatic418967fa.accept_16_5_7_11_1_2664 37 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 55 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 36 55 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 55 219 (accept_3_5 35 55 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 55 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 55 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 55 219
  (Polychromatic418967fa.accept_9_6_1_3_1_191 33 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 55 219 (accept_3_5 32 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  55 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 31 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 55 219 (Polychromatic418967fa.accept_18_12_1_3_1_7843 30 55 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 55 219 (accept_3_5 29 55 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 55 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 55 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 55 219
  (Polychromatic418967fa.accept_13_1_3_11_1_1289 27 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 55 219 (accept_3_5 26 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  55 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 25 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 55 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 24 55 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 55 219 (accept_3_5 23 55 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 55 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 55 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 55 219
  (Polychromatic418967fa.accept_10_1_5_9_1_157 21 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 55 219 (accept_3_5 20 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  55 219 (Polychromatic418967fa.accept_15_4_10_9_1_4298 19 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 55 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 18 55 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 55 219 (accept_3_5 17 55 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 55 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 55 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 55 219
  (Polychromatic418967fa.accept_7_1_6_2_1_18 15 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 55 219 (accept_3_5 14 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  55 219 (Polychromatic418967fa.accept_9_4_1_3_1_190 13 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 55 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 12 55 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 55 219 (accept_3_5 11 55 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 55 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 55 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 55 219
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 9 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 55 219 (accept_3_5 8 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 55
  219 (Polychromatic418967fa.accept_9_7_1_3_1_443 7 55 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 55 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 6 55 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 55 219 (accept_3_5 5 55 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 55 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 55 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 55 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 3 55
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 55 219 (accept_3_5 2 55 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 55 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 1 55
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 55
  219))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 54 219 (allA_succ_of_accept 53 54 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 53 54 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 54 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 52 54 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 54 219 3 17 18 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 54 219 (Polychromatic418967fa.accept_12_2_6_3_1_331 50
  54 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 54 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 49 54 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 54 219 3 16 18 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 54 219 (Polychromatic418967fa.accept_19_9_16_10_1_4701 47 54 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 54 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 46 54 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 54 219 3 15 18 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 54 219
  (Polychromatic418967fa.accept_12_8_6_3_1_366 44 54 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 54 219 (Polychromatic418967fa.accept_10_3_4_9_1_15 43 54 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 54 219 3 14 18 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 54 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 54
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 54 219
  (Polychromatic418967fa.accept_12_4_6_3_1_332 40 54 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 54 219 3 13 18 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 54 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 38 54 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 54 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 54 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 54 219 3 12 18 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 54 219
  (Polychromatic418967fa.accept_10_5_4_9_1_420 35 54 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 54 219 (Polychromatic418967fa.accept_12_10_6_3_1_786 34 54 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 54 219 3 11 18 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 54 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 32
  54 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 54 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 31 54 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 54 219 3 10 18 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 54 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 54 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 54 219 (Polychromatic418967fa.accept_10_8_4_9_1_1229 28 54 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 54 219 3 9 18 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 54 219
  (Polychromatic418967fa.accept_12_2_6_3_1_331 26 54 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 54 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 54 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 54 219 3 8 18 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 54 219 (Polychromatic418967fa.accept_10_3_4_9_1_15 23 54 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 54 219
  (Polychromatic418967fa.accept_12_10_6_3_1_786 22 54 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 54 219 3 7 18 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 54 219 (Polychromatic418967fa.accept_12_8_6_3_1_366 20 54 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 54 219 (Polychromatic418967fa.accept_16_3_6_11_1_2718 19 54
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 54 219 3 6 18 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 54 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 17 54 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 54 219 (Polychromatic418967fa.accept_12_4_6_3_1_332 16 54 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 54 219 3 5 18 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 54 219 (Polychromatic418967fa.accept_12_2_6_3_1_331 14 54 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 54 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 13 54 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 54 219 3 4 18 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 54 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 11 54 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 54 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 10 54 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 54 219 3 3 18 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 54 219
  (Polychromatic418967fa.accept_10_8_4_9_1_1229 8 54 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 54 219 (Polychromatic418967fa.accept_14_7_12_9_1_2926 7 54 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 54 219 3 2 18 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 54 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 54 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 54 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 4 54 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 54 219 3 1 18 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 54 219 (Polychromatic418967fa.accept_12_2_6_3_1_331 2 54 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 54 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 54 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 54
  219)))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 53 219 (allA_succ_of_accept 52 53 219 (accept_3_4
  52 53 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 53 219
  (Polychromatic418967fa.accept_9_6_8_3_1_183 51 53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 53 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 50 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 53 219 (accept_3_4 49 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 53 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 48 53 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 53 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 47
  53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 53 219 (accept_3_4 46 53
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 53 219
  (Polychromatic418967fa.accept_11_1_9_10_1_184 45 53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 53 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 53 219 (accept_3_4 43 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 53 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 53 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 53 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 41
  53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 53 219 (accept_3_4 40 53
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 53 219
  (Polychromatic418967fa.accept_16_7_5_11_1_4777 39 53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 53 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 53 219 (accept_3_4 37 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 53 219 (Polychromatic418967fa.accept_10_6_3_9_1_1207 36 53 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 53 219 (Polychromatic418967fa.accept_13_9_1_11_1_275
  35 53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 53 219 (accept_3_4 34
  53 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 53 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 33 53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 53 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 53 219 (accept_3_4 31 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 53 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 53 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 53 219 (Polychromatic418967fa.accept_9_2_8_3_1_181 29
  53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 53 219 (accept_3_4 28 53
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 53 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 27 53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 53 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 53 219 (accept_3_4 25 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 53 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 24 53 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 53 219 (Polychromatic418967fa.accept_9_5_8_3_1_437 23
  53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 53 219 (accept_3_4 22 53
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 53 219
  (Polychromatic418967fa.accept_12_9_5_3_1_782 21 53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 53 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 53 219 (accept_3_4 19 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 53 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 53 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 53 219 (Polychromatic418967fa.accept_15_2_8_9_1_4294
  17 53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 53 219 (accept_3_4 16
  53 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 53 219
  (Polychromatic418967fa.accept_9_6_8_3_1_183 15 53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 53 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 53 219 (accept_3_4 13 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 53 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 12 53 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 53 219 (Polychromatic418967fa.accept_9_2_8_3_1_181 11
  53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 53 219 (accept_3_4 10 53
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 53 219
  (Polychromatic418967fa.accept_12_9_5_3_1_782 9 53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 53 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 53 219 (accept_3_4 7 53 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 53 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 53 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 53 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 5
  53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 53 219 (accept_3_4 4 53 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 53 219 (Polychromatic418967fa.accept_13_3_1_11_1_1268
  3 53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 53 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 2 53 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 53 219 (accept_3_4 1 53 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 53
  219))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 52 219 (allA_succ_of_accept 51 52 219
  (Polychromatic418967fa.accept_9_6_7_3_1_436 51 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 52 219 (accept_3_5 50 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  52 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 52 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 48 52 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 52 219 (accept_3_5 47 52 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 52 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 46 52 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 52 219
  (Polychromatic418967fa.accept_19_7_14_10_1_6034 45 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 52 219 (accept_3_5 44 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  52 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 52 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 42 52 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 52 219 (accept_3_5 41 52 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 52 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 40 52 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 52 219
  (Polychromatic418967fa.accept_8_7_4_3_1_156 39 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 52 219 (accept_3_5 38 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  52 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 52 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 36 52 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 52 219 (accept_3_5 35 52 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 52 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 34 52 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 52 219
  (Polychromatic418967fa.accept_7_5_3_2_1_249 33 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 52 219 (accept_3_5 32 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  52 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 52 219 (Polychromatic418967fa.accept_12_6_4_3_1_361 30 52 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 52 219 (accept_3_5 29 52 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 52 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 28 52 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 52 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 27 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 52 219 (accept_3_5 26 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  52 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 52 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 24 52 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 52 219 (accept_3_5 23 52 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 52 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 22 52 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 52 219
  (Polychromatic418967fa.accept_10_1_2_9_1_152 21 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 52 219 (accept_3_5 20 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  52 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 52 219 (Polychromatic418967fa.accept_12_6_4_3_1_361 18 52 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 52 219 (accept_3_5 17 52 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 52 219 (Polychromatic418967fa.accept_15_1_7_9_1_20 16 52 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 52 219
  (Polychromatic418967fa.accept_7_1_3_2_1_13 15 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 52 219 (accept_3_5 14 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  52 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 52 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 12 52 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 52 219 (accept_3_5 11 52 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 52 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 10 52 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 52 219
  (Polychromatic418967fa.accept_11_9_8_10_1_934 9 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 52 219 (accept_3_5 8 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 52
  219 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 52 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 6 52 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 52 219 (accept_3_5 5 52 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 52 219 (Polychromatic418967fa.accept_9_4_7_3_1_43 4 52 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 52 219 (Polychromatic418967fa.accept_17_3_1_15_1_6835
  3 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 52 219 (accept_3_5 2 52
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 52 219 (Polychromatic418967fa.accept_6_1_4_3_1_14
  1 52 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 52
  219)))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 51 219 (allA_succ_of_accept 50 51 219
  (Polychromatic418967fa.accept_9_5_6_3_1_40 50 51 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 51 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 49 51 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 51 219 3 16 17 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 51 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 47
  51 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 51 219
  (Polychromatic418967fa.accept_9_1_6_3_1_177 46 51 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 51 219 3 15 17 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 51 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 44 51 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 51 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 43 51 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 51 219 3 14 17 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 51 219
  (Polychromatic418967fa.accept_9_5_6_3_1_40 41 51 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 51 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 40 51 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 51 219 3 13 17 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 51 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 38
  51 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 51 219
  (Polychromatic418967fa.accept_9_1_6_3_1_177 37 51 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 51 219 3 12 17 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 51 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 35 51 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 51 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 34 51 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 51 219 3 11 17 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 51 219
  (Polychromatic418967fa.accept_9_5_6_3_1_40 32 51 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 51 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 31 51 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 51 219 3 10 17 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 51 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 29
  51 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 51 219
  (Polychromatic418967fa.accept_9_1_6_3_1_177 28 51 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 51 219 3 9 17 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 51 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 26 51 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 51 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 25 51 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 51 219 3 8 17 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 51 219
  (Polychromatic418967fa.accept_9_5_6_3_1_40 23 51 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 51 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 22 51 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 51 219 3 7 17 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 51 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 20 51 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 51 219
  (Polychromatic418967fa.accept_9_1_6_3_1_177 19 51 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 51 219 3 6 17 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 51 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 17 51 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 51 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 16 51 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 51 219 3 5 17 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 51 219
  (Polychromatic418967fa.accept_9_5_6_3_1_40 14 51 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 51 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 13 51 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 51 219 3 4 17 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 51 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 11 51 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 51 219
  (Polychromatic418967fa.accept_9_1_6_3_1_177 10 51 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 51 219 3 3 17 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 51 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 8 51 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 51 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 7 51 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 51 219 3 2 17 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 51 219
  (Polychromatic418967fa.accept_9_5_6_3_1_40 5 51 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 51 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 4 51 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 51 219 3 1 17 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 51 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 2 51 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 51 219
  (Polychromatic418967fa.accept_9_1_6_3_1_177 1 51 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 51 219))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 50 219 (allA_succ_of_accept 49 50 219
  (accept_3_4 49 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 50 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 48 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 50 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 50 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 50 219 (accept_3_4 46 50 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 50 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 50 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 50 219 (Polychromatic418967fa.accept_9_8_5_3_1_777 44
  50 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 50 219 (accept_3_4 43 50
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 50 219
  (Polychromatic418967fa.accept_9_6_5_3_1_205 42 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 50 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 50 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 50 219 (accept_3_4 40 50 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 50 219 (Polychromatic418967fa.accept_16_7_2_11_1_931 39 50 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 50 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 38
  50 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 50 219 (accept_3_4 37 50
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 50 219
  (Polychromatic418967fa.accept_19_17_12_10_1_7404 36 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 50 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 50 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 50 219 (accept_3_4 34 50 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 50 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 50 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 50 219
  (Polychromatic418967fa.accept_22_10_6_21_1_8302 32 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 50 219 (accept_3_4 31 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  50 219 (Polychromatic418967fa.accept_12_6_2_3_1_354 30 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 50 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 50 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 50 219 (accept_3_4 28 50 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 50 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 27 50 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 50 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 26 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 50 219 (accept_3_4 25 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  50 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 24 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 50 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 50 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 50 219 (accept_3_4 22 50 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 50 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 50 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 50 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 20 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 50 219 (accept_3_4 19 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  50 219 (Polychromatic418967fa.accept_12_6_2_3_1_354 18 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 50 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 50 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 50 219 (accept_3_4 16 50 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 50 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 15 50 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 50 219
  (Polychromatic418967fa.accept_15_14_5_9_1_2284 14 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 50 219 (accept_3_4 13 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  50 219 (Polychromatic418967fa.accept_15_12_5_9_1_3234 12 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 50 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 50 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 50 219 (accept_3_4 10 50 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 50 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 50 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 50 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 8 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 50 219 (accept_3_4 7 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 50
  219 (Polychromatic418967fa.accept_7_6_1_2_1_230 6 50 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 50 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 50 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 50 219 (accept_3_4 4 50 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 50 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 3 50 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 50 219 (Polychromatic418967fa.accept_9_2_5_3_1_37 2 50
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 50 219 (accept_3_4 1 50 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 50 219)))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  49 219 (allA_succ_of_accept 48 49 219 (Polychromatic418967fa.accept_11_4_5_10_1_926 48 49 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 49 219 (accept_3_5 47 49 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 49 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 49 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 49 219
  (Polychromatic418967fa.accept_12_9_1_3_1_350 45 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 49 219 (accept_3_5 44 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  49 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 43 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 49 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 49 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 49 219 (accept_3_5 41 49 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 49 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 49 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 49 219
  (Polychromatic418967fa.accept_11_6_5_10_1_2724 39 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 49 219 (accept_3_5 38 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  49 219 (Polychromatic418967fa.accept_9_1_4_3_1_201 37 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 49 219 (Polychromatic418967fa.accept_15_6_4_9_1_1438 36 49 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 49 219 (accept_3_5 35 49 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 49 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 49 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 49 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 33 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 49 219 (accept_3_5 32 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  49 219 (Polychromatic418967fa.accept_16_15_1_11_1_3747 31 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 49 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 49 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 49 219 (accept_3_5 29 49 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 49 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 49 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 49 219
  (Polychromatic418967fa.accept_13_1_10_11_1_1280 27 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 49 219 (accept_3_5 26 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  49 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 25 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 49 219 (Polychromatic418967fa.accept_9_6_4_3_1_203 24 49 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 49 219 (accept_3_5 23 49 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 49 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 49 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 49 219
  (Polychromatic418967fa.accept_12_9_1_3_1_350 21 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 49 219 (accept_3_5 20 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  49 219 (Polychromatic418967fa.accept_9_1_4_3_1_201 19 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 49 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 49 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 49 219 (accept_3_5 17 49 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 49 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 49 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 49 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 15 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 49 219 (accept_3_5 14 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  49 219 (Polychromatic418967fa.accept_15_13_4_9_1_2283 13 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 49 219 (Polychromatic418967fa.accept_13_12_10_11_1_1279 12 49 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 49 219 (accept_3_5 11 49 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 49 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 49 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 49 219
  (Polychromatic418967fa.accept_12_9_1_3_1_350 9 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 49 219 (accept_3_5 8 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 49
  219 (Polychromatic418967fa.accept_9_7_4_3_1_204 7 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 49 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 49 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 49 219 (accept_3_5 5 49 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 49 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 49 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 49 219 (Polychromatic418967fa.accept_13_3_10_11_1_1293
  3 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 49 219 (accept_3_5 2 49
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 49 219 (Polychromatic418967fa.accept_9_1_4_3_1_201
  1 49 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 49
  219))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 48 219 (allA_succ_of_accept 47 48 219
  (Polychromatic418967fa.accept_10_7_8_9_1_785 47 48 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 48 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 46 48 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 48 219 3 15 16 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 48 219 (Polychromatic418967fa.accept_10_4_8_9_1_784 44
  48 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 48 219
  (Polychromatic418967fa.accept_7_1_6_2_1_18 43 48 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 48 219 3 14 16 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 48 219 (Polychromatic418967fa.accept_10_1_8_9_1_787 41 48 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 48 219 (Polychromatic418967fa.accept_13_1_9_11_1_703 40 48 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 48 219 3 13 16 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 48 219
  (Polychromatic418967fa.accept_7_3_6_2_1_90 38 48 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 48 219 (Polychromatic418967fa.accept_10_7_8_9_1_785 37 48 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 48 219 3 12 16 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 48 219 (Polychromatic418967fa.accept_15_5_3_9_1_283 35
  48 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 48 219
  (Polychromatic418967fa.accept_10_4_8_9_1_784 34 48 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 48 219 3 11 16 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 48 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 32 48 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 48 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 31 48 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 48 219 3 10 16 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 48 219
  (Polychromatic418967fa.accept_7_1_6_2_1_18 29 48 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 48 219 (Polychromatic418967fa.accept_13_2_9_11_1_258 28 48 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 48 219 3 9 16 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 48 219 (Polychromatic418967fa.accept_18_8_12_3_1_2708 26 48 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 48 219
  (Polychromatic418967fa.accept_7_4_6_2_1_451 25 48 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 48 219 3 8 16 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 48 219 (Polychromatic418967fa.accept_15_8_3_9_1_4220 23 48 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 48 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 22 48 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 48 219 3 7 16 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 48 219
  (Polychromatic418967fa.accept_13_7_9_11_1_705 20 48 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 48 219 (Polychromatic418967fa.accept_18_1_12_3_1_6426 19 48 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 48 219 3 6 16 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 48 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 17 48 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 48 219
  (Polychromatic418967fa.accept_11_5_4_10_1_524 16 48 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 48 219 3 5 16 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 48 219 (Polychromatic418967fa.accept_10_4_8_9_1_784 14 48 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 48 219 (Polychromatic418967fa.accept_15_13_3_9_1_1482 13 48
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 48 219 3 4 16 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 48 219
  (Polychromatic418967fa.accept_7_4_6_2_1_451 11 48 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 48 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 10 48 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 48 219 3 3 16 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 48 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 8 48 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 48 219
  (Polychromatic418967fa.accept_10_7_8_9_1_785 7 48 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 48 219 3 2 16 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 48 219 (Polychromatic418967fa.accept_11_5_4_10_1_524 5 48 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 48 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 4 48 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 48 219 3 1 16 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 48 219
  (Polychromatic418967fa.accept_13_2_9_11_1_258 2 48 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 48 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 1 48 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 48 219)))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 47 219
  (allA_succ_of_accept 46 47 219 (accept_3_4 46 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  47 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 45 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 47 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 47 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 47 219 (accept_3_4 43 47 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 47 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 42 47 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 47 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 41 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 47 219 (accept_3_4 40 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  47 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 39 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 47 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 38 47 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 47 219 (accept_3_4 37 47 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 47 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 36 47 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 47 219
  (Polychromatic418967fa.accept_9_8_2_3_1_447 35 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 47 219 (accept_3_4 34 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  47 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 33 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 47 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 47 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 47 219 (accept_3_4 31 47 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 47 219 (Polychromatic418967fa.accept_13_4_8_11_1_1937 30 47 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 47 219
  (Polychromatic418967fa.accept_11_7_3_10_1_1461 29 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 47 219 (accept_3_4 28 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  47 219 (Polychromatic418967fa.accept_13_1_8_11_1_724 27 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 47 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 47 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 47 219 (accept_3_4 25 47 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 47 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 24 47 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 47 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 23 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 47 219 (accept_3_4 22 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  47 219 (Polychromatic418967fa.accept_12_9_11_3_1_772 21 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 47 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 47 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 47 219 (accept_3_4 19 47 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 47 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 18 47 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 47 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 17 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 47 219 (accept_3_4 16 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  47 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 47 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 47 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 47 219 (accept_3_4 13 47 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 47 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 12 47 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 47 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 11 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 47 219 (accept_3_4 10 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  47 219 (Polychromatic418967fa.accept_12_9_11_3_1_772 9 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 47 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 47 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 47 219 (accept_3_4 7 47 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 47 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 6 47 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 47 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 5 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 47 219 (accept_3_4 4 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 47
  219 (Polychromatic418967fa.accept_7_3_5_2_1_17 3 47 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 47 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 47 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 47 219 (accept_3_4 1 47 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 47 219))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 46 219 (allA_succ_of_accept 45
  46 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 46 219 (accept_3_5 44 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 46 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 46 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 46 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 42 46 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 46 219 (accept_3_5 41 46 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 46 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 40
  46 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 46 219
  (Polychromatic418967fa.accept_21_18_4_9_1_8484 39 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 46 219 (accept_3_5 38 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  46 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 46 219 (Polychromatic418967fa.accept_15_6_1_9_1_1476 36 46 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 46 219 (accept_3_5 35 46 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 46 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 34 46 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 46 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 33 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 46 219 (accept_3_5 32 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  46 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 46 219 (Polychromatic418967fa.accept_12_6_10_3_1_1313 30 46 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 46 219 (accept_3_5 29 46 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 46 219 (Polychromatic418967fa.accept_25_3_21_19_1_12978 28 46
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 46 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 27 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 46 219 (accept_3_5 26 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  46 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 46 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 24 46 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 46 219 (accept_3_5 23 46 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 46 219 (Polychromatic418967fa.accept_9_4_1_3_1_190 22 46 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 46 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 46 219 (accept_3_5 20 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  46 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 46 219 (Polychromatic418967fa.accept_12_6_10_3_1_1313 18 46 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 46 219 (accept_3_5 17 46 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 46 219 (Polychromatic418967fa.accept_9_7_1_3_1_443 16 46 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 46 219
  (Polychromatic418967fa.accept_9_6_1_3_1_191 15 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 46 219 (accept_3_5 14 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  46 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 46 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 12 46 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 46 219 (accept_3_5 11 46 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 46 219 (Polychromatic418967fa.accept_15_10_1_9_1_5356 10 46 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 46 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 46 219 (accept_3_5 8 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 46
  219 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 46 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 46 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 6 46 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 46 219 (accept_3_5 5 46 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 46 219 (Polychromatic418967fa.accept_9_4_1_3_1_190 4 46 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 46 219 (Polychromatic418967fa.accept_10_3_6_9_1_779 3
  46 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 46 219 (accept_3_5 2 46 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 46 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 46
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 46
  219)))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 45 219 (allA_succ_of_accept 44 45 219
  (Polychromatic418967fa.accept_10_4_5_9_1_1231 44 45 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 45 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 43 45 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 45 219 3 14 15 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 45 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 41
  45 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 45 219
  (Polychromatic418967fa.accept_7_5_3_2_1_249 40 45 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 45 219 3 13 15 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 45 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 45 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 45 219 (Polychromatic418967fa.accept_12_1_9_3_1_370 37 45 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 45 219 3 12 15 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 45 219
  (Polychromatic418967fa.accept_11_2_1_10_1_196 35 45 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 45 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 45 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 45 219 3 11 15 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 45 219 (Polychromatic418967fa.accept_18_14_9_3_1_6421
  32 45 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 45 219
  (Polychromatic418967fa.accept_10_1_5_9_1_157 31 45 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 45 219 3 10 15 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 45 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 29 45 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 45 219 (Polychromatic418967fa.accept_19_9_7_10_1_1170 28 45
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 45 219 3 9 15 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 45 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 26 45 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 45 219 (Polychromatic418967fa.accept_12_1_9_3_1_370 25 45 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 45 219 3 8 15 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 45 219 (Polychromatic418967fa.accept_12_11_9_3_1_792 23 45 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 45 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 22 45 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 45 219 3 7 15 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 45 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 20 45 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 45 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 19 45 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 45 219 3 6 15 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 45 219
  (Polychromatic418967fa.accept_12_5_9_3_1_85 17 45 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 45 219 (Polychromatic418967fa.accept_10_6_5_9_1_1233 16 45 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 45 219 3 5 15 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 45 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 45 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 45 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 13 45 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 45 219 3 4 15 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 45 219 (Polychromatic418967fa.accept_10_1_5_9_1_157 11 45 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 45 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 45 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 45 219 3 3 15 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 45 219
  (Polychromatic418967fa.accept_7_1_3_2_1_13 8 45 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 45 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 7 45 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 45 219 3 2 15 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 45 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 5 45 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 45 219
  (Polychromatic418967fa.accept_10_4_5_9_1_1231 4 45 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 45 219 3 1 15 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 45 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 45 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 45 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 1 45 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 45
  219))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 44 219 (allA_succ_of_accept 43 44 219 (accept_3_4 43 44
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 44 219
  (Polychromatic418967fa.accept_9_6_8_3_1_183 42 44 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 44 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 44 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 44 219 (accept_3_4 40 44 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 44 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 39 44 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 44 219 (Polychromatic418967fa.accept_9_2_8_3_1_181 38
  44 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 44 219 (accept_3_4 37 44
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 44 219
  (Polychromatic418967fa.accept_15_6_14_9_1_1471 36 44 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 44 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 44 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 44 219 (accept_3_4 34 44 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 44 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 33 44 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 44 219 (Polychromatic418967fa.accept_9_5_8_3_1_437 32
  44 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 44 219 (accept_3_4 31 44
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 44 219
  (Polychromatic418967fa.accept_12_6_8_3_1_82 30 44 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 44 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 44 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 44 219 (accept_3_4 28 44 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 44 219 (Polychromatic418967fa.accept_15_12_14_9_1_778 27 44 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 44 219
  (Polychromatic418967fa.accept_16_10_12_11_1_346 26 44 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 44 219 (accept_3_4 25 44 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  44 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 24 44 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 44 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 44 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 44 219 (accept_3_4 22 44 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 44 219 (Polychromatic418967fa.accept_14_7_2_9_1_2093 21 44 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 44 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 20 44 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 44 219 (accept_3_4 19 44 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  44 219 (Polychromatic418967fa.accept_10_8_4_9_1_1229 18 44 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 44 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 44 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 44 219 (accept_3_4 16 44 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 44 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 15 44 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 44 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 14 44 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 44 219 (accept_3_4 13 44 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  44 219 (Polychromatic418967fa.accept_15_12_14_9_1_778 12 44 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 44 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 44 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 44 219 (accept_3_4 10 44 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 44 219 (Polychromatic418967fa.accept_18_9_8_3_1_2702 9 44 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 44 219
  (Polychromatic418967fa.accept_10_8_4_9_1_1229 8 44 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 44 219 (accept_3_4 7 44 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 44
  219 (Polychromatic418967fa.accept_9_6_8_3_1_183 6 44 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 44 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 44 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 44 219 (accept_3_4 4 44 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 44 219 (Polychromatic418967fa.accept_10_3_4_9_1_15 3 44 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 44 219 (Polychromatic418967fa.accept_9_2_8_3_1_181 2
  44 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 44 219 (accept_3_4 1 44 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 44 219)))))))))))))))))))))))))))))))))))))))))))) (allB_succ 43
  219 (allA_succ_of_accept 42 43 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 42 43 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 43 219 (accept_3_5 41 43 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 43 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 43 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 43 219
  (Polychromatic418967fa.accept_21_18_1_9_1_12977 39 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 43 219 (accept_3_5 38 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  43 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 37 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 43 219 (Polychromatic418967fa.accept_10_6_3_9_1_1207 36 43 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 43 219 (accept_3_5 35 43 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 43 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 43 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 43 219
  (Polychromatic418967fa.accept_9_6_7_3_1_436 33 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 43 219 (accept_3_5 32 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  43 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 31 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 43 219 (Polychromatic418967fa.accept_18_12_7_3_1_2666 30 43 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 43 219 (accept_3_5 29 43 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 43 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 43 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 43 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 27 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 43 219 (accept_3_5 26 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  43 219 (Polychromatic418967fa.accept_13_12_4_11_1_1925 25 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 43 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 24 43 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 43 219 (accept_3_5 23 43 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 43 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 43 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 43 219
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 21 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 43 219 (accept_3_5 20 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  43 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 19 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 43 219 (Polychromatic418967fa.accept_15_3_13_9_1_3196 18 43 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 43 219 (accept_3_5 17 43 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 43 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 43 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 43 219
  (Polychromatic418967fa.accept_9_6_7_3_1_436 15 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 43 219 (accept_3_5 14 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  43 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 13 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 43 219 (Polychromatic418967fa.accept_13_12_4_11_1_1925 12 43 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 43 219 (accept_3_5 11 43 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 43 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 43 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 43 219
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 9 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 43 219 (accept_3_5 8 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 43
  219 (Polychromatic418967fa.accept_13_7_4_11_1_1967 7 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 43 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 6 43 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 43 219 (accept_3_5 5 43 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 43 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 43 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 43 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 3 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 43 219 (accept_3_5 2 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 43
  219 (Polychromatic418967fa.accept_9_1_7_3_1_41 1 43 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 43 219))))))))))))))))))))))))))))))))))))))))))) (allB_succ 42 219 (allA_succ_of_accept 41 42 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 41 42 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 42 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 40 42 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 42 219 3 13 14 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 42 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 38
  42 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 42 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 37 42 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 42 219 3 12 14 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 42 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 35 42 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 42 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 34 42 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 42 219 3 11 14 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 42 219
  (Polychromatic418967fa.accept_9_5_6_3_1_40 32 42 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 42 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 31 42 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 42 219 3 10 14 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 42 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 42
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 42 219
  (Polychromatic418967fa.accept_9_1_6_3_1_177 28 42 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 42 219 3 9 14 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 42 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 26 42 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 42 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 42 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 42 219 3 8 14 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 42 219
  (Polychromatic418967fa.accept_9_5_6_3_1_40 23 42 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 42 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 22 42 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 42 219 3 7 14 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 42 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 20 42 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 42 219
  (Polychromatic418967fa.accept_9_1_6_3_1_177 19 42 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 42 219 3 6 14 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 42 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 42 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 42 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 16 42 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 42 219 3 5 14 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 42 219
  (Polychromatic418967fa.accept_9_5_6_3_1_40 14 42 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 42 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 42 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 42 219 3 4 14 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 42 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 11 42 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 42 219
  (Polychromatic418967fa.accept_9_1_6_3_1_177 10 42 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 42 219 3 3 14 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 42 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 8 42 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 42 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 7 42 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 42 219 3 2 14 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 42 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 5 42 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 42 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 4 42 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 42 219 3 1 14 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 42 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 2 42 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 42 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 1 42 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 42 219)))))))))))))))))))))))))))))))))))))))))) (allB_succ 41 219 (allA_succ_of_accept 40 41 219
  (accept_3_4 40 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 41 219
  (Polychromatic418967fa.accept_7_4_6_2_1_451 39 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 41 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 41 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 41 219 (accept_3_4 37 41 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 41 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 36 41 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 41 219 (Polychromatic418967fa.accept_9_8_5_3_1_777 35
  41 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 41 219 (accept_3_4 34 41
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 41 219
  (Polychromatic418967fa.accept_9_6_5_3_1_205 33 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 41 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 41 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 41 219 (accept_3_4 31 41 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 41 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 41 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 41 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 29
  41 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 41 219 (accept_3_4 28 41
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 41 219
  (Polychromatic418967fa.accept_21_6_20_9_1_6943 27 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 41 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 41 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 41 219 (accept_3_4 25 41 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 41 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 24 41 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 41 219
  (Polychromatic418967fa.accept_13_10_2_11_1_1920 23 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 41 219 (accept_3_4 22 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  41 219 (Polychromatic418967fa.accept_12_9_5_3_1_782 21 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 41 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 41 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 41 219 (accept_3_4 19 41 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 41 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 41 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 41 219
  (Polychromatic418967fa.accept_7_3_6_2_1_90 17 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 41 219 (accept_3_4 16 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  41 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 15 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 41 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 41 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 41 219 (accept_3_4 13 41 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 41 219 (Polychromatic418967fa.accept_10_2_1_9_1_1248 12 41 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 41 219
  (Polychromatic418967fa.accept_7_4_6_2_1_451 11 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 41 219 (accept_3_4 10 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  41 219 (Polychromatic418967fa.accept_11_9_8_10_1_934 9 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 41 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 41 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 41 219 (accept_3_4 7 41 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 41 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 41 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 41 219
  (Polychromatic418967fa.accept_10_5_1_9_1_791 5 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 41 219 (accept_3_4 4 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 41
  219 (Polychromatic418967fa.accept_7_3_6_2_1_90 3 41 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 41 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 41 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 41 219 (accept_3_4 1 41 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 41 219))))))))))))))))))))))))))))))))))))))))) (allB_succ 40 219 (allA_succ_of_accept 39 40 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 39 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 40 219 (accept_3_5 38 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  40 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 40 219 (Polychromatic418967fa.accept_11_3_7_10_1_180 36 40 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 40 219 (accept_3_5 35 40 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 40 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 34 40 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 40 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 33 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 40 219 (accept_3_5 32 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  40 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 40 219 (Polychromatic418967fa.accept_12_6_4_3_1_361 30 40 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 40 219 (accept_3_5 29 40 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 40 219 (Polychromatic418967fa.accept_9_1_4_3_1_201 28 40 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 40 219
  (Polychromatic418967fa.accept_15_12_10_9_1_798 27 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 40 219 (accept_3_5 26 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  40 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 40 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 24 40 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 40 219 (accept_3_5 23 40 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 40 219 (Polychromatic418967fa.accept_13_9_1_11_1_275 22 40 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 40 219
  (Polychromatic418967fa.accept_13_8_1_11_1_1284 21 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 40 219 (accept_3_5 20 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  40 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 40 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 18 40 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 40 219 (accept_3_5 17 40 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 40 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 16 40 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 40 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 15 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 40 219 (accept_3_5 14 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  40 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 40 219 (Polychromatic418967fa.accept_13_12_1_11_1_1917 12 40 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 40 219 (accept_3_5 11 40 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 40 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 10 40 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 40 219
  (Polychromatic418967fa.accept_13_9_1_11_1_275 9 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 40 219 (accept_3_5 8 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 40
  219 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 40 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 40 219 (Polychromatic418967fa.accept_9_6_4_3_1_203 6 40 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 40 219 (accept_3_5 5 40 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 40 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 4 40 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 40 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 3 40
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 40 219 (accept_3_5 2 40 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 40 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 40
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 40
  219)))))))))))))))))))))))))))))))))))))))) (allB_succ 39 219 (allA_succ_of_accept 38 39 219
  (Polychromatic418967fa.accept_11_5_6_10_1_1432 38 39 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 39 219 (Polychromatic418967fa.accept_16_5_7_11_1_2664 37 39 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 39 219 3 12 13 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 39 219 (Polychromatic418967fa.accept_16_3_7_11_1_1723
  35 39 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 39 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 34 39 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 39 219 3 11 13 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 39 219 (Polychromatic418967fa.accept_19_13_1_10_1_8963 32 39 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 39 219 (Polychromatic418967fa.accept_16_15_7_11_1_3760 31 39
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 39 219 3 10 13 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 39 219
  (Polychromatic418967fa.accept_21_8_18_9_1_5329 29 39 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 39 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 28 39 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 39 219 3 9 13 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 39 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 26 39 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 39 219
  (Polychromatic418967fa.accept_19_6_1_10_1_7449 25 39 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 39 219 3 8 13 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 39 219 (Polychromatic418967fa.accept_19_4_1_10_1_7447 23 39 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 39 219 (Polychromatic418967fa.accept_19_3_1_10_1_2193 22 39
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 39 219 3 7 13 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 39 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 20 39 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 39 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 19 39 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 39 219 3 6 13 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 39 219 (Polychromatic418967fa.accept_19_17_1_10_1_4671 17 39
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 39 219
  (Polychromatic418967fa.accept_11_5_6_10_1_1432 16 39 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 39 219 3 5 13 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 39 219 (Polychromatic418967fa.accept_19_14_1_10_1_11713 14 39 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 39 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 13 39 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 39 219 3 4 13 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 39 219
  (Polychromatic418967fa.accept_17_11_5_15_1_8144 11 39 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 39 219 (Polychromatic418967fa.accept_17_10_5_15_1_4332 10 39 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 39 219 3 3 13 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 39 219 (Polychromatic418967fa.accept_21_8_18_9_1_5329 8 39 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 39 219
  (Polychromatic418967fa.accept_17_7_5_15_1_3184 7 39 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 39 219 3 2 13 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 39 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 5 39 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 39 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 4 39 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 39 219 3 1 13 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 39 219
  (Polychromatic418967fa.accept_14_2_11_9_1_2925 2 39 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 39 219 (Polychromatic418967fa.accept_21_1_18_9_1_5290 1 39 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 39 219))))))))))))))))))))))))))))))))))))))) (allB_succ 38 219
  (allA_succ_of_accept 37 38 219 (accept_3_4 37 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  38 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 36 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 38 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 38 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 38 219 (accept_3_4 34 38 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 38 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 38 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 38 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 32 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 38 219 (accept_3_4 31 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  38 219 (Polychromatic418967fa.accept_12_6_2_3_1_354 30 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 38 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 38 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 38 219 (accept_3_4 28 38 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 38 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 27 38 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 38 219
  (Polychromatic418967fa.accept_7_5_3_2_1_249 26 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 38 219 (accept_3_4 25 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  38 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 24 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 38 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 38 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 38 219 (accept_3_4 22 38 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 38 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 38 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 38 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 20 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 38 219 (accept_3_4 19 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  38 219 (Polychromatic418967fa.accept_12_6_2_3_1_354 18 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 38 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 38 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 38 219 (accept_3_4 16 38 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 38 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 15 38 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 38 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 14 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 38 219 (accept_3_4 13 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  38 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 12 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 38 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 38 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 38 219 (accept_3_4 10 38 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 38 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 38 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 38 219
  (Polychromatic418967fa.accept_7_1_3_2_1_13 8 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 38 219 (accept_3_4 7 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 38
  219 (Polychromatic418967fa.accept_7_6_3_2_1_461 6 38 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 38 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 38 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 38 219 (accept_3_4 4 38 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 38 219 (Polychromatic418967fa.accept_15_3_8_9_1_795 3 38 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 38 219 (Polychromatic418967fa.accept_15_2_8_9_1_4294 2
  38 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 38 219 (accept_3_4 1 38 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 38 219)))))))))))))))))))))))))))))))))))))) (allB_succ 37 219
  (allA_succ_of_accept 36 37 219 (Polychromatic418967fa.accept_19_17_18_10_1_7485 36 37 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 37 219 (accept_3_5 35 37 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 37 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 37 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 37 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 33
  37 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 37 219 (accept_3_5 32 37
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 37 219
  (Polychromatic418967fa.accept_9_4_1_3_1_190 31 37 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 37 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 37 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 37 219 (accept_3_5 29 37 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 37 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 37 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 37 219 (Polychromatic418967fa.accept_11_5_4_10_1_524
  27 37 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 37 219 (accept_3_5 26
  37 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 37 219
  (Polychromatic418967fa.accept_9_7_1_3_1_443 25 37 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 37 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 24 37 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 37 219 (accept_3_5 23 37 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 37 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 37 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 37 219 (Polychromatic418967fa.accept_12_9_1_3_1_350
  21 37 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 37 219 (accept_3_5 20
  37 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 37 219
  (Polychromatic418967fa.accept_27_19_10_3_1_12976 19 37 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 37 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 37 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 37 219 (accept_3_5 17 37 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 37 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 37 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 37 219
  (Polychromatic418967fa.accept_9_6_1_3_1_191 15 37 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 37 219 (accept_3_5 14 37 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  37 219 (Polychromatic418967fa.accept_9_4_1_3_1_190 13 37 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 37 219 (Polychromatic418967fa.accept_10_2_7_9_1_783 12 37 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 37 219 (accept_3_5 11 37 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 37 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 37 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 37 219
  (Polychromatic418967fa.accept_12_9_1_3_1_350 9 37 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 37 219 (accept_3_5 8 37 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 37
  219 (Polychromatic418967fa.accept_9_7_1_3_1_443 7 37 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 37 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 37 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 37 219 (accept_3_5 5 37 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 37 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 37 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 37 219 (Polychromatic418967fa.accept_21_3_16_9_1_8528
  3 37 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 37 219 (accept_3_5 2 37
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 37 219 (Polychromatic418967fa.accept_15_1_7_9_1_20
  1 37 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 37
  219))))))))))))))))))))))))))))))))))))) (allB_succ 36 219 (allA_succ_of_accept 35 36 219
  (Polychromatic418967fa.accept_10_5_6_9_1_2235 35 36 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 36 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 34 36 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 36 219 3 11 12 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 36 219 (Polychromatic418967fa.accept_21_11_15_9_1_3868
  32 36 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 36 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 31 36 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 36 219 3 10 12 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 36 219 (Polychromatic418967fa.accept_11_7_3_10_1_1461 29 36 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 36 219 (Polychromatic418967fa.accept_13_2_10_11_1_1276 28 36
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 36 219 3 9 12 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 36 219
  (Polychromatic418967fa.accept_15_11_6_9_1_3236 26 36 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 36 219 (Polychromatic418967fa.accept_10_5_6_9_1_2235 25 36 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 36 219 3 8 12 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 36 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 23 36 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 36 219
  (Polychromatic418967fa.accept_16_6_4_11_1_1719 22 36 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 36 219 3 7 12 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 36 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 20 36 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 36 219 (Polychromatic418967fa.accept_15_4_6_9_1_2269 19 36 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 36 219 3 6 12 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 36 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 17 36 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 36 219 (Polychromatic418967fa.accept_13_3_10_11_1_1293 16 36 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 36 219 3 5 12 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 36 219 (Polychromatic418967fa.accept_13_1_10_11_1_1280 14 36
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 36 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 13 36 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 36 219 3 4 12 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 36 219 (Polychromatic418967fa.accept_15_11_6_9_1_3236 11 36 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 36 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 10 36 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 36 219 3 3 12 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 36 219
  (Polychromatic418967fa.accept_13_8_10_11_1_2730 8 36 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 36 219 (Polychromatic418967fa.accept_8_7_4_3_1_156 7 36 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 36 219 3 2 12 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 36 219 (Polychromatic418967fa.accept_10_5_6_9_1_2235 5 36 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 36 219
  (Polychromatic418967fa.accept_13_4_10_11_1_1908 4 36 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 36 219 3 1 12 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 36 219 (Polychromatic418967fa.accept_13_2_10_11_1_1276 2 36 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 36 219 (Polychromatic418967fa.accept_13_1_10_11_1_1280 1 36 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 36 219))))))))))))))))))))))))))))))))))))
  (allB_succ 35 219 (allA_succ_of_accept 34 35 219 (accept_3_4 34 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 35 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 33 35 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 35 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 35 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 35 219 (accept_3_4 31 35 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 35 219 (Polychromatic418967fa.accept_14_2_7_9_1_2937
  30 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 35 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 29 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 35 219 (accept_3_4 28 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  35 219 (Polychromatic418967fa.accept_13_1_9_11_1_703 27 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 35 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 35 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 35 219 (accept_3_4 25 35 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 35 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 24 35 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 35 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 23 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 35 219 (accept_3_4 22 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  35 219 (Polychromatic418967fa.accept_10_1_5_9_1_157 21 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 35 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 35 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 35 219 (accept_3_4 19 35 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 35 219 (Polychromatic418967fa.accept_15_3_5_9_1_764 18 35 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 35 219
  (Polychromatic418967fa.accept_20_17_15_19_1_12975 17 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 35 219 (accept_3_4 16 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 35 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 35 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 35 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 35 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 35 219 (accept_3_4 13 35 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 35 219 (Polychromatic418967fa.accept_11_1_2_10_1_1426
  12 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 35 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 11 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 35 219 (accept_3_4 10 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  35 219 (Polychromatic418967fa.accept_12_9_11_3_1_772 9 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 35 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 35 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 35 219 (accept_3_4 7 35 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 35 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 6 35 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 35 219
  (Polychromatic418967fa.accept_9_5_8_3_1_437 5 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 35 219 (accept_3_4 4 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 35
  219 (Polychromatic418967fa.accept_15_3_5_9_1_764 3 35 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 35 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 35 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 35 219 (accept_3_4 1 35 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 35 219))))))))))))))))))))))))))))))))))) (allB_succ 34 219 (allA_succ_of_accept 33 34 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 33 34 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 34 219 (accept_3_5 32 34 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  34 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 34 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 34 219 (Polychromatic418967fa.accept_12_6_10_3_1_1313 30 34 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 34 219 (accept_3_5 29 34 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 34 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 28 34 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 34 219
  (Polychromatic418967fa.accept_13_1_8_11_1_724 27 34 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 34 219 (accept_3_5 26 34 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  34 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 34 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 34 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 24 34 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 34 219 (accept_3_5 23 34 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 34 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 22 34 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 34 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 34 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 34 219 (accept_3_5 20 34 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  34 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 34 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 34 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 18 34 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 34 219 (accept_3_5 17 34 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 34 219 (Polychromatic418967fa.accept_13_3_8_11_1_1906 16 34 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 34 219
  (Polychromatic418967fa.accept_7_1_6_2_1_18 15 34 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 34 219 (accept_3_5 14 34 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  34 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 34 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 34 219 (Polychromatic418967fa.accept_15_12_4_9_1_3204 12 34 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 34 219 (accept_3_5 11 34 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 34 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 10 34 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 34 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 34 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 34 219 (accept_3_5 8 34 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 34
  219 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 34 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 34 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 6 34 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 34 219 (accept_3_5 5 34 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 34 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 4 34 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 34 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 3 34
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 34 219 (accept_3_5 2 34 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 34 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 34
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 34 219))))))))))))))))))))))))))))))))))
  (allB_succ 33 219 (allA_succ_of_accept 32 33 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 32 33 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 33 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 31 33 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 33 219 3 10 11 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 33 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 29 33 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 33 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 28 33 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 33 219 3 9 11 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 33 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 26 33 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 33 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 25 33 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 33 219 3 8 11 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 33 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 23 33 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 33 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 22 33 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 33 219 3 7 11 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 33 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 20 33 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 33 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 19 33 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 33 219 3 6 11 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 33 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 17 33 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 33 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 16 33 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 33 219 3 5 11 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 33 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 33 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 33 219
  (Polychromatic418967fa.accept_9_4_6_3_1_179 13 33 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 33 219 3 4 11 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 33 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 11 33 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 33 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 33 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 33 219 3 3 11 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 33 219
  (Polychromatic418967fa.accept_9_8_6_3_1_457 8 33 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 33 219 (Polychromatic418967fa.accept_9_7_6_3_1_456 7 33 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 33 219 3 2 11 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 33 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 5 33 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 33 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 4 33 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 33 219 3 1 11 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 33 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 33 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 33 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 1 33 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 33 219)))))))))))))))))))))))))))))))))
  (allB_succ 32 219 (allA_succ_of_accept 31 32 219 (accept_3_4 31 32 219 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 32 219 (Polychromatic418967fa.accept_12_6_8_3_1_82 30 32 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 32 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 32 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 32 219 (accept_3_4 28 32 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 32 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 27
  32 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 32 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 26 32 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 32 219 (accept_3_4 25 32 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  32 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 24 32 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 32 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 32 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 32 219 (accept_3_4 22 32 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 32 219 (Polychromatic418967fa.accept_10_1_2_9_1_152 21 32 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 32 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 20 32 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 32 219 (accept_3_4 19 32 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  32 219 (Polychromatic418967fa.accept_12_6_8_3_1_82 18 32 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 32 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 32 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 32 219 (accept_3_4 16 32 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 32 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 15 32 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 32 219
  (Polychromatic418967fa.accept_22_14_10_21_1_8310 14 32 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 32 219 (accept_3_4 13 32 219 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 32 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 12 32 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 32 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 32 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 32 219 (accept_3_4 10 32 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 32 219 (Polychromatic418967fa.accept_18_9_14_3_1_6407
  9 32 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 32 219
  (Polychromatic418967fa.accept_9_8_5_3_1_777 8 32 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 32 219 (accept_3_4 7 32 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 32
  219 (Polychromatic418967fa.accept_7_6_4_2_1_236 6 32 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 32 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 32 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 32 219 (accept_3_4 4 32 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 32 219 (Polychromatic418967fa.accept_19_3_13_10_1_7461 3 32 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 32 219 (Polychromatic418967fa.accept_9_2_5_3_1_37 2 32
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 32 219 (accept_3_4 1 32 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 32 219)))))))))))))))))))))))))))))))) (allB_succ 31 219
  (allA_succ_of_accept 30 31 219 (Polychromatic418967fa.accept_11_8_9_10_1_503 30 31 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 31 219 (accept_3_5 29 31 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 31 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 31 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 31 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 27
  31 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 31 219 (accept_3_5 26 31
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 31 219
  (Polychromatic418967fa.accept_9_7_4_3_1_204 25 31 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 31 219 (Polychromatic418967fa.accept_9_6_4_3_1_203 24 31 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 31 219 (accept_3_5 23 31 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 31 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 31 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 31 219 (Polychromatic418967fa.accept_12_9_7_3_1_1309
  21 31 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 31 219 (accept_3_5 20
  31 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 31 219
  (Polychromatic418967fa.accept_7_5_3_2_1_249 19 31 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 31 219 (Polychromatic418967fa.accept_10_8_1_9_1_413 18 31 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 31 219 (accept_3_5 17 31 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 31 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 31 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 31 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 15
  31 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 31 219 (accept_3_5 14 31
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 31 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 13 31 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 31 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 12 31 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 31 219 (accept_3_5 11 31 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 31 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 31 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 31 219 (Polychromatic418967fa.accept_12_9_7_3_1_1309 9
  31 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 31 219 (accept_3_5 8 31 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 31 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 7
  31 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 31 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 6 31 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 31 219 (accept_3_5 5 31 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 31
  219 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 31 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 31 219 (Polychromatic418967fa.accept_13_3_5_11_1_716 3 31 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 31 219 (accept_3_5 2 31 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 31 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 1 31 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 31 219))))))))))))))))))))))))))))))) (allB_succ 30 219
  (allA_succ_of_accept 29 30 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 30 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 30 219 (Polychromatic418967fa.accept_12_4_6_3_1_332 28 30 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 30 219 3 9 10 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 30 219
  (Polychromatic418967fa.accept_12_2_6_3_1_331 26 30 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 30 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 30 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 30 219 3 8 10 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 30 219 (Polychromatic418967fa.accept_13_10_4_11_1_1969 23 30
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 30 219
  (Polychromatic418967fa.accept_12_10_6_3_1_786 22 30 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 30 219 3 7 10 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 30 219 (Polychromatic418967fa.accept_11_9_8_10_1_934 20 30 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 30 219 (Polychromatic418967fa.accept_13_6_4_11_1_282 19 30 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 30 219 3 6 10 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 30 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 17 30 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 30 219 (Polychromatic418967fa.accept_12_4_6_3_1_332 16 30 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 30 219 3 5 10 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 30 219 (Polychromatic418967fa.accept_12_2_6_3_1_331 14 30 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 30 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 13 30 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 30 219 3 4 10 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 30 219 (Polychromatic418967fa.accept_14_11_2_9_1_5873 11 30 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 30 219 (Polychromatic418967fa.accept_12_10_6_3_1_786 10 30 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 30 219 3 3 10 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 30 219
  (Polychromatic418967fa.accept_12_8_6_3_1_366 8 30 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 30 219 (Polychromatic418967fa.accept_13_7_4_11_1_1967 7 30 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 30 219 3 2 10 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 30 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 30 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 30 219
  (Polychromatic418967fa.accept_12_4_6_3_1_332 4 30 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 30 219 3 1 10 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 30 219 (Polychromatic418967fa.accept_12_2_6_3_1_331 2 30 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 30 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 30 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 30 219)))))))))))))))))))))))))))))) (allB_succ
  29 219 (allA_succ_of_accept 28 29 219 (accept_3_4 28 29 219 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 29 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 27 29 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 29 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 29 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 29 219 (accept_3_4 25 29 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 29 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 24
  29 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 29 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 23 29 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 29 219 (accept_3_4 22 29 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  29 219 (Polychromatic418967fa.accept_12_9_5_3_1_782 21 29 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 29 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 29 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 29 219 (accept_3_4 19 29 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 29 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 29 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 29 219
  (Polychromatic418967fa.accept_7_3_1_2_1_247 17 29 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 29 219 (accept_3_4 16 29 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  29 219 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 29 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 29 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 29 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 29 219 (accept_3_4 13 29 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 29 219 (Polychromatic418967fa.accept_15_12_14_9_1_778 12 29 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 29 219
  (Polychromatic418967fa.accept_22_11_7_21_1_9879 11 29 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 29 219 (accept_3_4 10 29 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  29 219 (Polychromatic418967fa.accept_12_9_5_3_1_782 9 29 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 29 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 29 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 29 219 (accept_3_4 7 29 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 29 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 29 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 29 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 5 29 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 29 219 (accept_3_4 4 29 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 29
  219 (Polychromatic418967fa.accept_7_3_1_2_1_247 3 29 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 29 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 29 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 29 219 (accept_3_4 1 29 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 29 219))))))))))))))))))))))))))))) (allB_succ 28 219 (allA_succ_of_accept 27 28 219
  (Polychromatic418967fa.accept_10_7_8_9_1_785 27 28 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 28 219 (accept_3_5 26 28 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  28 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 28 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 28 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 24 28 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 28 219 (accept_3_5 23 28 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 28 219 (Polychromatic418967fa.accept_9_4_1_3_1_190 22 28 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 28 219
  (Polychromatic418967fa.accept_10_1_8_9_1_787 21 28 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 28 219 (accept_3_5 20 28 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  28 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 28 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 28 219 (Polychromatic418967fa.accept_12_6_4_3_1_361 18 28 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 28 219 (accept_3_5 17 28 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 28 219 (Polychromatic418967fa.accept_9_7_1_3_1_443 16 28 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 28 219
  (Polychromatic418967fa.accept_8_7_4_3_1_156 15 28 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 28 219 (accept_3_5 14 28 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  28 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 28 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 28 219 (Polychromatic418967fa.accept_19_12_9_10_1_12974 12 28 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 28 219 (accept_3_5 11 28 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 28 219 (Polychromatic418967fa.accept_13_10_2_11_1_1920 10 28
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 28 219
  (Polychromatic418967fa.accept_13_9_2_11_1_1964 9 28 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 28 219 (accept_3_5 8 28 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 28
  219 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 28 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 28 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 6 28 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 28 219 (accept_3_5 5 28 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 28 219 (Polychromatic418967fa.accept_9_4_1_3_1_190 4 28 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 28 219 (Polychromatic418967fa.accept_13_3_2_11_1_1999
  3 28 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 28 219 (accept_3_5 2 28
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 28 219 (Polychromatic418967fa.accept_6_1_4_3_1_14
  1 28 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 28 219))))))))))))))))))))))))))))
  (allB_succ 27 219 (allA_succ_of_accept 26 27 219 (Polychromatic418967fa.accept_11_4_5_10_1_926 26 27 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 27 219
  (Polychromatic418967fa.accept_7_4_6_2_1_451 25 27 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 27 219 3 8 9 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 27 219 (Polychromatic418967fa.accept_13_10_1_11_1_1961 23 27 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 27 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 22 27 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 27 219 3 7 9 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 27 219
  (Polychromatic418967fa.accept_13_7_1_11_1_732 20 27 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 27 219 (Polychromatic418967fa.accept_15_4_12_9_1_773 19 27 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 27 219 3 6 9 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 27 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 17 27 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 27 219
  (Polychromatic418967fa.accept_13_3_1_11_1_1268 16 27 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 27 219 3 5 9 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 27 219 (Polychromatic418967fa.accept_15_14_12_9_1_3216 14 27 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 27 219 (Polychromatic418967fa.accept_18_13_9_3_1_5114 13 27
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 27 219 3 4 9 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 27 219
  (Polychromatic418967fa.accept_7_4_6_2_1_451 11 27 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 27 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 10 27 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 27 219 3 3 9 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 27 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 8 27 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 27 219
  (Polychromatic418967fa.accept_13_7_1_11_1_732 7 27 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 27 219 3 2 9 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 27 219 (Polychromatic418967fa.accept_15_5_12_9_1_2253 5 27 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 27 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 4 27 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 27 219 3 1 9 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 27 219
  (Polychromatic418967fa.accept_10_2_7_9_1_783 2 27 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 27 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 1 27 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 27 219))))))))))))))))))))))))))) (allB_succ 26 219 (allA_succ_of_accept 25
  26 219 (accept_3_4 25 26 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 26 219
  (Polychromatic418967fa.accept_7_3_5_2_1_17 24 26 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 26 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 26 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 26 219 (accept_3_4 22 26 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 26 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 26 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 26 219 (Polychromatic418967fa.accept_9_2_8_3_1_181 20
  26 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 26 219 (accept_3_4 19 26
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 26 219
  (Polychromatic418967fa.accept_7_4_5_2_1_243 18 26 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 26 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 26 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 26 219 (accept_3_4 16 26 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 26 219 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 26 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 26 219 (Polychromatic418967fa.accept_9_5_8_3_1_437 14
  26 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 26 219 (accept_3_4 13 26
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 26 219
  (Polychromatic418967fa.accept_16_12_10_11_1_2667 12 26 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 26 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 26 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 26 219 (accept_3_4 10 26 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 26 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 26 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 26 219
  (Polychromatic418967fa.accept_22_8_4_21_1_6561 8 26 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 26 219 (accept_3_4 7 26 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 26
  219 (Polychromatic418967fa.accept_9_6_8_3_1_183 6 26 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 26 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 26 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 26 219 (accept_3_4 4 26 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 26 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 3 26 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 26 219 (Polychromatic418967fa.accept_9_2_8_3_1_181 2
  26 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 26 219 (accept_3_4 1 26 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 26 219)))))))))))))))))))))))))) (allB_succ 25 219
  (allA_succ_of_accept 24 25 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 24 25 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 25 219 (accept_3_5 23 25 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 25 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 25 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 25 219 (Polychromatic418967fa.accept_10_1_5_9_1_157
  21 25 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 25 219 (accept_3_5 20
  25 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 25 219
  (Polychromatic418967fa.accept_7_5_4_2_1_235 19 25 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 25 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 25 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 25 219 (accept_3_5 17 25 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 25 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 25 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 25 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 15
  25 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 25 219 (accept_3_5 14 25
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 25 219
  (Polychromatic418967fa.accept_7_6_4_2_1_236 13 25 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 25 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 12 25 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 25 219 (accept_3_5 11 25 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 25 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 25 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 25 219 (Polychromatic418967fa.accept_12_9_1_3_1_350 9
  25 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 25 219 (accept_3_5 8 25 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 25 219 (Polychromatic418967fa.accept_11_7_3_10_1_1461
  7 25 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 25 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 25 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 25 219 (accept_3_5 5 25 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 25
  219 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 25 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 25 219 (Polychromatic418967fa.accept_15_3_10_9_1_769 3 25 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 25 219 (accept_3_5 2 25 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 25 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 1 25 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 25 219))))))))))))))))))))))))) (allB_succ 24 219
  (allA_succ_of_accept 23 24 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 23 24 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 24 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 22 24 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 24 219 3 7 8 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 24 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 20 24 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 24 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 19 24 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 24 219 3 6 8 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 24 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 17 24 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 24 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 16 24 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 24 219 3 5 8 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 24 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 14 24 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 24 219 (Polychromatic418967fa.accept_7_6_3_2_1_461 13 24 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 24 219 3 4 8 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 24 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 11 24 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 24 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 10 24 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 24 219 3 3 8 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 24 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 8 24 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 24 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 7 24 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 24 219 3 2 8 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 24 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 5 24 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 24 219 (Polychromatic418967fa.accept_9_4_6_3_1_179 4 24 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 24 219 3 1 8 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 24 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 2 24 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 24 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 1 24 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 24 219)))))))))))))))))))))))) (allB_succ 23 219 (allA_succ_of_accept 22 23
  219 (accept_3_4 22 23 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 23 219
  (Polychromatic418967fa.accept_12_9_11_3_1_772 21 23 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 23 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 23 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 23 219 (accept_3_4 19 23 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 23 219 (Polychromatic418967fa.accept_15_3_8_9_1_795 18 23 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 23 219 (Polychromatic418967fa.accept_9_8_5_3_1_777 17
  23 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 23 219 (accept_3_4 16 23
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 23 219
  (Polychromatic418967fa.accept_9_6_5_3_1_205 15 23 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 23 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 23 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 23 219 (accept_3_4 13 23 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 23 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 12 23 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 23 219 (Polychromatic418967fa.accept_9_2_5_3_1_37 11
  23 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 23 219 (accept_3_4 10 23
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 23 219
  (Polychromatic418967fa.accept_11_9_1_10_1_920 9 23 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 23 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 23 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 23 219 (accept_3_4 7 23 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 23 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 6 23 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 23 219 (Polychromatic418967fa.accept_16_5_7_11_1_2664
  5 23 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 23 219 (accept_3_4 4 23
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 23 219
  (Polychromatic418967fa.accept_13_3_10_11_1_1293 3 23 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 23 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 23 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 23 219 (accept_3_4 1 23 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 23 219))))))))))))))))))))))) (allB_succ 22 219 (allA_succ_of_accept 21 22 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 22 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 22 219 (accept_3_5 20 22 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  22 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 22 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 22 219 (Polychromatic418967fa.accept_12_6_10_3_1_1313 18 22 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 22 219 (accept_3_5 17 22 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 22 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 16 22 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 22 219
  (Polychromatic418967fa.accept_9_6_4_3_1_203 15 22 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 22 219 (accept_3_5 14 22 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  22 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 22 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 22 219 (Polychromatic418967fa.accept_19_12_3_10_1_10420 12 22 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 22 219 (accept_3_5 11 22 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 22 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 10 22 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 22 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 22 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 22 219 (accept_3_5 8 22 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 22
  219 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 22 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 22 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 6 22 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 22 219 (accept_3_5 5 22 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 22 219 (Polychromatic418967fa.accept_16_4_6_11_1_3753 4 22 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 22 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 3
  22 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 22 219 (accept_3_5 2 22 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 22 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 22
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 22 219)))))))))))))))))))))) (allB_succ 21
  219 (allA_succ_of_accept 20 21 219 (Polychromatic418967fa.accept_25_20_21_19_1_12973 20 21 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 21 219 (Polychromatic418967fa.accept_12_7_9_3_1_767
  19 21 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 21 219 3 6 7 73 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 21 219
  (Polychromatic418967fa.accept_12_5_9_3_1_85 17 21 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 21 219 (Polychromatic418967fa.accept_13_3_8_11_1_1906 16 21 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 21 219 3 5 7 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 21 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 21 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 21 219
  (Polychromatic418967fa.accept_12_1_9_3_1_370 13 21 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 21 219 3 4 7 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 21 219 (Polychromatic418967fa.accept_12_11_9_3_1_792 11 21 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 21 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 21 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 21 219 3 3 7 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 21 219
  (Polychromatic418967fa.accept_10_8_1_9_1_413 8 21 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 21 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 7 21 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 21 219 3 2 7 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 21 219 (Polychromatic418967fa.accept_10_5_1_9_1_791 5 21 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 21 219
  (Polychromatic418967fa.accept_13_4_8_11_1_1937 4 21 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 21 219 3 1 7 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 21 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 21 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 21 219 (Polychromatic418967fa.accept_12_1_9_3_1_370 1 21 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 21 219))))))))))))))))))))) (allB_succ 20 219
  (allA_succ_of_accept 19 20 219 (accept_3_4 19 20 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  20 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 18 20 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 20 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 20 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 20 219 (accept_3_4 16 20 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 20 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 15 20 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 20 219
  (Polychromatic418967fa.accept_9_5_2_3_1_194 14 20 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 20 219 (accept_3_4 13 20 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  20 219 (Polychromatic418967fa.accept_11_1_9_10_1_184 12 20 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 20 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 20 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 20 219 (accept_3_4 10 20 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 20 219 (Polychromatic418967fa.accept_13_9_7_11_1_1292 9 20 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 20 219
  (Polychromatic418967fa.accept_7_1_6_2_1_18 8 20 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 20 219 (accept_3_4 7 20 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 20
  219 (Polychromatic418967fa.accept_9_6_2_3_1_771 6 20 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 20 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 20 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 20 219 (accept_3_4 4 20 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 20 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 3 20 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 20 219 (Polychromatic418967fa.accept_21_2_20_9_1_2507
  2 20 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 20 219 (accept_3_4 1 20
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 20 219)))))))))))))))))))) (allB_succ 19 219
  (allA_succ_of_accept 18 19 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 18 19 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 19 219 (accept_3_5 17 19 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 19 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 19 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 19 219 (Polychromatic418967fa.accept_9_6_1_3_1_191 15
  19 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 19 219 (accept_3_5 14 19
  219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 19 219
  (Polychromatic418967fa.accept_9_4_1_3_1_190 13 19 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 19 219 (Polychromatic418967fa.accept_15_12_4_9_1_3204 12 19 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 19 219 (accept_3_5 11 19 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 19 219 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 19 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 19 219 (Polychromatic418967fa.accept_11_9_8_10_1_934 9
  19 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 19 219 (accept_3_5 8 19 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 19 219 (Polychromatic418967fa.accept_9_7_1_3_1_443 7
  19 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 19 219
  (Polychromatic418967fa.accept_9_6_1_3_1_191 6 19 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 19 219 (accept_3_5 5 19 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 19
  219 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 19 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 19 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 3 19 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 19 219 (accept_3_5 2 19 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 19 219 (Polychromatic418967fa.accept_24_1_19_3_1_12972 1 19 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 19 219))))))))))))))))))) (allB_succ 18 219 (allA_succ_of_accept 17
  18 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 18 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 18 219 (Polychromatic418967fa.accept_12_4_6_3_1_332 16 18 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 18 219 3 5 6 73 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 18 219 (Polychromatic418967fa.accept_10_4_8_9_1_784 14
  18 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 18 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 13 18 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 18 219 3 4 6 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 18 219 (Polychromatic418967fa.accept_10_1_8_9_1_787 11 18 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 18 219 (Polychromatic418967fa.accept_12_10_6_3_1_786 10 18 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 18 219 3 3 6 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 18 219
  (Polychromatic418967fa.accept_12_8_6_3_1_366 8 18 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 18 219 (Polychromatic418967fa.accept_10_7_8_9_1_785 7 18 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 18 219 3 2 6 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 18 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 18 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 18 219
  (Polychromatic418967fa.accept_10_4_8_9_1_784 4 18 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 18 219 3 1 6 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 18 219 (Polychromatic418967fa.accept_12_2_6_3_1_331 2 18 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 18 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 18 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 18 219)))))))))))))))))) (allB_succ 17 219
  (allA_succ_of_accept 16 17 219 (accept_3_4 16 17 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  17 219 (Polychromatic418967fa.accept_7_1_3_2_1_13 15 17 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 17 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 17 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 17 219 (accept_3_4 13 17 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 17 219 (Polychromatic418967fa.accept_7_5_3_2_1_249 12 17 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 17 219
  (Polychromatic418967fa.accept_9_2_8_3_1_181 11 17 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 17 219 (accept_3_4 10 17 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  17 219 (Polychromatic418967fa.accept_12_9_5_3_1_782 9 17 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 17 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 17 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 17 219 (accept_3_4 7 17 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 17 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 17 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 17 219
  (Polychromatic418967fa.accept_7_5_3_2_1_249 5 17 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 17 219 (accept_3_4 4 17 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 17
  219 (Polychromatic418967fa.accept_21_3_17_9_1_9958 3 17 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 17 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 17 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 17 219 (accept_3_4 1 17 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 17 219))))))))))))))))) (allB_succ 16 219 (allA_succ_of_accept 15 16 219
  (Polychromatic418967fa.accept_9_6_7_3_1_436 15 16 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 16 219 (accept_3_5 14 16 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  16 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 16 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 16 219 (Polychromatic418967fa.accept_21_12_16_9_1_8497 12 16 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 16 219 (accept_3_5 11 16 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 16 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 10 16 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 16 219
  (Polychromatic418967fa.accept_19_9_16_10_1_4701 9 16 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 16 219 (accept_3_5 8 16 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 16
  219 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 16 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 16 219 (Polychromatic418967fa.accept_9_6_7_3_1_436 6 16 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 16 219 (accept_3_5 5 16 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 16 219 (Polychromatic418967fa.accept_9_4_7_3_1_43 4 16 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 16 219 (Polychromatic418967fa.accept_10_3_6_9_1_779 3
  16 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 16 219 (accept_3_5 2 16 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 16 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 16
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 16 219)))))))))))))))) (allB_succ 15 219
  (allA_succ_of_accept 14 15 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 14 15 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 15 219 (Polychromatic418967fa.accept_7_6_1_2_1_230 13 15 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 15 219 3 4 5 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 15 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 11 15 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 15 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 10 15 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 15 219 3 3 5 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 15 219 (Polychromatic418967fa.accept_9_8_6_3_1_457 8 15 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 15 219
  (Polychromatic418967fa.accept_9_7_6_3_1_456 7 15 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 15 219 3 2 5 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 15 219 (Polychromatic418967fa.accept_9_5_6_3_1_40 5 15 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 15 219 (Polychromatic418967fa.accept_8_4_7_3_1_144 4 15 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 15 219 3 1 5 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 15 219
  (Polychromatic418967fa.accept_9_2_6_3_1_178 2 15 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 15 219 (Polychromatic418967fa.accept_9_1_6_3_1_177 1 15 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 15 219))))))))))))))) (allB_succ 14 219 (allA_succ_of_accept 13 14 219
  (accept_3_4 13 14 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 14 219
  (Polychromatic418967fa.accept_13_12_1_11_1_1917 12 14 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 14 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 14 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 14 219 (accept_3_4 10 14 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 14 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 14 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 14 219 (Polychromatic418967fa.accept_9_8_5_3_1_777 8
  14 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 14 219 (accept_3_4 7 14 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 14 219 (Polychromatic418967fa.accept_9_6_5_3_1_205 6
  14 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 14 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 5 14 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 14 219 (accept_3_4 4 14 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 14
  219 (Polychromatic418967fa.accept_10_3_4_9_1_15 3 14 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 14 219 (Polychromatic418967fa.accept_9_2_5_3_1_37 2 14 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 14 219 (accept_3_4 1 14 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 14 219)))))))))))))) (allB_succ 13 219 (allA_succ_of_accept 12 13 219
  (Polychromatic418967fa.accept_11_1_2_10_1_1426 12 13 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 13 219 (accept_3_5 11 13 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  13 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 13 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 13 219 (Polychromatic418967fa.accept_12_9_1_3_1_350 9 13 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 13 219 (accept_3_5 8 13 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 13 219 (Polychromatic418967fa.accept_9_7_4_3_1_204 7 13 219 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 13 219
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 13 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 13 219 (accept_3_5 5 13 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 13
  219 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 13 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 13 219 (Polychromatic418967fa.accept_7_3_6_2_1_90 3 13 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 13 219 (accept_3_5 2 13 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 13 219 (Polychromatic418967fa.accept_7_1_6_2_1_18 1 13 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 13 219))))))))))))) (allB_succ 12 219 (allA_succ_of_accept 11 12
  219 (Polychromatic418967fa.accept_7_4_5_2_1_243 11 12 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 12 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 10 12 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 12 219 3 3 4 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 12 219 (Polychromatic418967fa.accept_16_8_12_11_1_3697 8 12 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 12 219
  (Polychromatic418967fa.accept_8_7_4_3_1_156 7 12 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 12 219 3 2 4 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 12 219 (Polychromatic418967fa.accept_15_5_12_9_1_2253 5 12 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 12 219 (Polychromatic418967fa.accept_7_4_5_2_1_243 4 12 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 12 219 3 1 4 73 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 12 219
  (Polychromatic418967fa.accept_11_2_1_10_1_196 2 12 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 12 219 (Polychromatic418967fa.accept_10_1_2_9_1_152 1 12 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 12 219)))))))))))) (allB_succ 11 219 (allA_succ_of_accept 10 11 219
  (accept_3_4 10 11 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 11 219
  (Polychromatic418967fa.accept_12_9_11_3_1_772 9 11 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 11 219 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 11 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 11 219 (accept_3_4 7 11 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 11 219 (Polychromatic418967fa.accept_7_6_4_2_1_236 6 11 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 11 219 (Polychromatic418967fa.accept_7_5_4_2_1_235 5
  11 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 11 219 (accept_3_4 4 11 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 11 219 (Polychromatic418967fa.accept_19_3_11_10_1_2184
  3 11 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 11 219
  (Polychromatic418967fa.accept_6_2_5_3_1_16 2 11 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 11 219 (accept_3_4 1 11 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 11
  219))))))))))) (allB_succ 10 219 (allA_succ_of_accept 9 10 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 10 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 10 219 (accept_3_5 8 10 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 10 219 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 10
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 10 219
  (Polychromatic418967fa.accept_7_6_3_2_1_461 6 10 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 10 219 (accept_3_5 5 10 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 10
  219 (Polychromatic418967fa.accept_9_4_1_3_1_190 4 10 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 10 219 (Polychromatic418967fa.accept_13_3_10_11_1_1293 3 10 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 10 219 (accept_3_5 2 10 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 10 219 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 10 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 10 219)))))))))) (allB_succ 9 219 (allA_succ_of_accept 8 9 219
  (Polychromatic418967fa.accept_11_8_9_10_1_503 8 9 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 9 219 (Polychromatic418967fa.accept_12_7_9_3_1_767 7 9 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 9 219 3 2 3 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 9 219 (Polychromatic418967fa.accept_12_5_9_3_1_85 5 9 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 9 219
  (Polychromatic418967fa.accept_16_4_9_11_1_7159 4 9 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 9 219 3 1 3 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 9 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 9 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 9 219 (Polychromatic418967fa.accept_11_1_9_10_1_184 1 9 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 9 219))))))))) (allB_succ 8 219
  (allA_succ_of_accept 7 8 219 (accept_3_4 7 8 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 8 219
  (Polychromatic418967fa.accept_7_6_1_2_1_230 6 8 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 8 219 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 8 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 8 219 (accept_3_4 4 8 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 8 219 (Polychromatic418967fa.accept_7_3_1_2_1_247 3 8 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 8 219 (Polychromatic418967fa.accept_9_2_8_3_1_181 2 8
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 8 219 (accept_3_4 1 8 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 8 219)))))))) (allB_succ 7 219 (allA_succ_of_accept 6 7 219
  (Polychromatic418967fa.accept_9_6_7_3_1_436 6 7 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 7 219 (accept_3_5 5 7 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 7 219
  (Polychromatic418967fa.accept_6_4_1_3_1_77 4 7 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 7 219 (Polychromatic418967fa.accept_11_3_7_10_1_180 3 7 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 7 219 (accept_3_5 2 7 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 7 219 (Polychromatic418967fa.accept_9_1_7_3_1_41 1 7 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 7 219))))))) (allB_succ 6 219 (allA_succ_of_accept 5 6 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 5 6 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 6 219 (Polychromatic418967fa.accept_7_4_6_2_1_451 4 6 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 6 219 3 1 2 73 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 6 219 (Polychromatic418967fa.accept_9_2_6_3_1_178 2 6 219
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 6 219
  (Polychromatic418967fa.accept_4_1_2_3_1_9 1 6 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 6 219)))))) (allB_succ 5 219 (allA_succ_of_accept 4 5 219 (accept_3_4 4 5 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 5 219 (Polychromatic418967fa.accept_7_3_5_2_1_17 3 5 219 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 5 219 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 5
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 5 219 (accept_3_4 1 5 219
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 5 219))))) (allB_succ 4 219 (allA_succ_of_accept 3 4 219
  (Polychromatic418967fa.accept_10_3_4_9_1_15 3 4 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 4 219 (accept_3_5 2 4 219 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 4 219
  (Polychromatic418967fa.accept_6_1_4_3_1_14 1 4 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 4 219)))) (allB_succ 3 219 (allA_succ_of_accept 2 3 219 (Polychromatic418967fa.accept_13_2_3_11_1_1287 2 3
  219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 3 219
  (Polychromatic418967fa.accept_7_1_3_2_1_13 1 3 219 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 3 219))) (allB_succ 2 219 (allA_succ_of_accept 1 2 219 (accept_3_4 1 2 219 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 2 219)) (allB_two
  219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


