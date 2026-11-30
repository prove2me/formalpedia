-- Prove2me | Definitions.hex_73.hex_58.Def_Polychromatic418967fa_Branch279_Segment000
-- name    : Polychromatic418967fa_Branch279_Segment000
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:49:45.946429+00:00
-- url     : https://prove2.me/theorems/73588f4d-f04c-42c9-aa6a-6727a2645d4c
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

def Polychromatic418967fa.branch_279_segment_000 : allB 100 279 :=
  allB_succ 99 279 (allA_succ_of_accept 98 99 279 (Polychromatic418967fa.accept_19_3_4_13_1_4864 98 99 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 99 279
  (Polychromatic418967fa.accept_21_13_15_6_1_3556 97 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 99 279 3 32 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 95 99 279 (Polychromatic418967fa.accept_16_15_3_7_1_3389 95 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 99 279 (Polychromatic418967fa.accept_21_10_15_6_1_5090 94 99
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 99 279 3 31 33 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 99 279
  (Polychromatic418967fa.accept_8_4_3_7_1_491 92 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 99 279 (Polychromatic418967fa.accept_14_7_1_13_1_357 91 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 99 279 9 10 11 31 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 99 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 89
  99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 99 279
  (Polychromatic418967fa.accept_21_4_15_6_1_8327 88 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 99 279 3 29 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 86 99 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 86 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 99 279 (Polychromatic418967fa.accept_19_9_4_13_1_9120 85 99
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 99 279 3 28 33 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 99 279
  (Polychromatic418967fa.accept_19_7_4_13_1_6319 83 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 99 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 82 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 99 279 9 9 11 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 99 279 (Polychromatic418967fa.accept_13_2_8_6_1_2390 80 99 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 99 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 79 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 99 279 3 26 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 77 99 279 (Polychromatic418967fa.accept_14_7_1_13_1_357 77 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 99 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 76 99 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 99 279 3 25 33 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 99 279
  (Polychromatic418967fa.accept_16_10_3_7_1_8094 74 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 99 279 (Polychromatic418967fa.accept_16_9_3_7_1_6883 73 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 99 279 9 8 11 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 99 279 (Polychromatic418967fa.accept_19_14_4_13_1_7779 71 99
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 99 279
  (Polychromatic418967fa.accept_22_4_11_15_1_17108 70 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 69 99 279 3 23 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 68 99 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 68 99 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 99 279
  (Polychromatic418967fa.accept_13_2_8_6_1_2390 67 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 99 279 3 22 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 65 99 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 65 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 99 279 (Polychromatic418967fa.accept_19_7_4_13_1_6319 64 99
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 99 279 9 7 11 31 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 99 279
  (Polychromatic418967fa.accept_21_20_15_6_1_11282 62 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 99 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 61 99 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 99 279 3 20 33 93 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 99 279
  (Polychromatic418967fa.accept_16_11_3_7_1_2375 59 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 99 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 58 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 99 279 3 19 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 99 279
  (Polychromatic418967fa.accept_22_12_11_15_1_15664 56 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 99 279 (Polychromatic418967fa.accept_17_4_14_7_1_4965 55 99 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 99 279 9 6 11 31 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 99 279
  (Polychromatic418967fa.accept_13_1_8_6_1_1016 53 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 99 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 52 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 99 279 3 17 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 99 279 (Polychromatic418967fa.accept_13_11_8_6_1_1023
  50 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 99 279
  (Polychromatic418967fa.accept_14_7_1_13_1_357 49 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 99 279 3 16 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 99 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 47 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 99 279 (Polychromatic418967fa.accept_19_8_4_13_1_4912 46 99
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 99 279 9 5 11 31 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 99 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 44 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 99 279 (Polychromatic418967fa.accept_16_11_3_7_1_2375 43 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 99 279 3 14 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 99 279 (Polychromatic418967fa.accept_13_2_8_6_1_2390
  41 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 99 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 40 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 99 279 3 13 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 99 279 (Polychromatic418967fa.accept_17_4_14_7_1_4965 38 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 99 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 37 99 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 99 279 9 4 11 31 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 99 279
  (Polychromatic418967fa.accept_14_7_1_13_1_357 35 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 99 279 (Polychromatic418967fa.accept_19_15_4_13_1_4939 34 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 99 279 3 11 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 99 279 (Polychromatic418967fa.accept_21_11_15_6_1_3667
  32 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 99 279
  (Polychromatic418967fa.accept_16_15_3_7_1_3389 31 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 99 279 3 10 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 99 279 (Polychromatic418967fa.accept_19_10_4_13_1_14484 29 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 99 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 28 99 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 99 279 9 3 11 31 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 99 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 26 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 99 279 (Polychromatic418967fa.accept_16_9_3_7_1_6883 25 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 99 279 3 8 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 99 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 23 99 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 99 279
  (Polychromatic418967fa.accept_19_3_4_13_1_4864 22 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 99 279 3 7 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 99 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 20 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 99 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 19 99 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 99 279 9 2 11 31 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 99 279
  (Polychromatic418967fa.accept_19_17_4_13_1_4828 17 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 99 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 16 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 99 279 3 5 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 99 279 (Polychromatic418967fa.accept_13_1_8_6_1_1016 14 99 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 99 279
  (Polychromatic418967fa.accept_21_13_15_6_1_3556 13 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 99 279 3 4 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 99 279 (Polychromatic418967fa.accept_13_11_8_6_1_1023 11 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 99 279 (Polychromatic418967fa.accept_16_10_3_7_1_8094 10 99
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 99 279 9 1 11 31 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 99 279
  (Polychromatic418967fa.accept_17_8_14_7_1_6203 8 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 99 279 (Polychromatic418967fa.accept_14_7_1_13_1_357 7 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 99 279 3 2 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 99 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 5 99 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 99 279
  (Polychromatic418967fa.accept_8_4_3_7_1_491 4 99 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 99 279 3 1 33 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 99 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 2 99 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 99 279 (Polychromatic418967fa.accept_13_1_8_6_1_1016 1 99 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 99
  279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 98
  279 (allA_succ_of_accept 97 98 279 (accept_3_4 97 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 98 279 (Polychromatic418967fa.accept_17_11_13_7_1_3795 96 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 98 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 95 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 98 279 (accept_3_4 94 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 93 98 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 98 279
  (Polychromatic418967fa.accept_13_1_7_6_1_142 92 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 98 279 (accept_3_4 91 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90
  98 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 90 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 89 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 98 279 (accept_3_4 88 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 98 279 (Polychromatic418967fa.accept_10_7_8_9_1_785 87 98 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 98 279
  (Polychromatic418967fa.accept_19_10_3_13_1_6284 86 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 98 279 (accept_3_4 85 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84
  98 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 84 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 98 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 83 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 98 279 (accept_3_4 82 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 81 98 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 98 279
  (Polychromatic418967fa.accept_19_4_3_13_1_6317 80 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 98 279 (accept_3_4 79 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78
  98 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 78 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 77 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 98 279 (accept_3_4 76 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 98 279 (Polychromatic418967fa.accept_16_11_2_7_1_3374 75 98 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 98 279
  (Polychromatic418967fa.accept_10_4_8_9_1_784 74 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 98 279 (accept_3_4 73 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72
  98 279 (Polychromatic418967fa.accept_21_9_14_6_1_11308 72 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 98 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 98 279 (accept_3_4 70 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 98 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 98 279
  (Polychromatic418967fa.accept_19_11_3_13_1_9178 68 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 98 279 (accept_3_4 67 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66
  98 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 66 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 65 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 98 279 (accept_3_4 64 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 98 279 (Polychromatic418967fa.accept_15_3_8_9_1_795 63 98 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 98 279
  (Polychromatic418967fa.accept_15_2_8_9_1_4294 62 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 98 279 (accept_3_4 61 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60
  98 279 (Polychromatic418967fa.accept_11_5_10_4_1_1157 60 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 98 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 98 279 (accept_3_4 58 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 98 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 98 279
  (Polychromatic418967fa.accept_13_4_7_6_1_2359 56 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 98 279 (accept_3_4 55 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  98 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 54 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 98 279 (accept_3_4 52 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 98 279 (Polychromatic418967fa.accept_10_1_8_9_1_787 51 98 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 98 279
  (Polychromatic418967fa.accept_19_12_3_13_1_4911 50 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 98 279 (accept_3_4 49 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  98 279 (Polychromatic418967fa.accept_13_9_7_6_1_1673 48 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 98 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 98 279 (accept_3_4 46 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 98 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 98 279
  (Polychromatic418967fa.accept_10_4_8_9_1_784 44 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 98 279 (accept_3_4 43 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  98 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 42 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 98 279 (accept_3_4 40 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 98 279 (Polychromatic418967fa.accept_18_3_8_9_1_1956 39 98 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 98 279
  (Polychromatic418967fa.accept_11_5_10_4_1_1157 38 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 98 279 (accept_3_4 37 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  98 279 (Polychromatic418967fa.accept_17_2_13_7_1_5011 36 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 98 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 98 279 (accept_3_4 34 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 98 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 98 279
  (Polychromatic418967fa.accept_15_2_8_9_1_4294 32 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 98 279 (accept_3_4 31 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  98 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 30 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 98 279 (accept_3_4 28 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 98 279 (Polychromatic418967fa.accept_10_7_8_9_1_785 27 98 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 98 279
  (Polychromatic418967fa.accept_19_7_3_13_1_3492 26 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 98 279 (accept_3_4 25 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  98 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 24 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 98 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 98 279 (accept_3_4 22 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 98 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 98 279
  (Polychromatic418967fa.accept_21_20_14_6_1_15737 20 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 98 279 (accept_3_4 19 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 98 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 18 98 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 98 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 98 279 (accept_3_4 16 98 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 98 279
  (Polychromatic418967fa.accept_28_15_14_27_1_17107 15 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 98 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 14 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 98 279 (accept_3_4 13 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 98 279 (Polychromatic418967fa.accept_13_12_7_6_1_1015 12 98 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 98 279
  (Polychromatic418967fa.accept_6_5_2_3_1_81 11 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 98 279 (accept_3_4 10 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 98 279 (Polychromatic418967fa.accept_19_8_3_13_1_4863 8 98 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 98 279 (accept_3_4 7 98 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 98 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 6 98 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 98 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 98
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 98 279 (accept_3_4 4 98 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 98 279 (Polychromatic418967fa.accept_15_3_8_9_1_795 3
  98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 98 279
  (Polychromatic418967fa.accept_15_2_8_9_1_4294 2 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 98 279 (accept_3_4 1 98 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 98
  279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 97
  279 (allA_succ_of_accept 96 97 279 (Polychromatic418967fa.accept_18_6_7_9_1_4250 96 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 97 279 (accept_3_5 95 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 94 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 97 279
  (Polychromatic418967fa.accept_12_9_1_3_1_350 93 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 97 279 (accept_3_5 92 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91
  97 279 (Polychromatic418967fa.accept_15_1_7_9_1_20 91 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 90 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 97 279 (accept_3_5 89 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 97 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 88 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 97 279
  (Polychromatic418967fa.accept_17_2_12_7_1_7429 87 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 97 279 (accept_3_5 86 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85
  97 279 (Polychromatic418967fa.accept_36_13_25_27_1_17106 85 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 97 279 (Polychromatic418967fa.accept_19_8_2_13_1_2328 84 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 97 279 (accept_3_5 83 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 82 97 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 97 279
  (Polychromatic418967fa.accept_12_9_1_3_1_350 81 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 97 279 (accept_3_5 80 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79
  97 279 (Polychromatic418967fa.accept_11_2_9_4_1_310 79 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 78 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 97 279 (accept_3_5 77 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 97 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 97 279
  (Polychromatic418967fa.accept_18_3_7_9_1_5486 75 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 97 279 (accept_3_5 74 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73
  97 279 (Polychromatic418967fa.accept_15_13_7_9_1_3210 73 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 97 279 (Polychromatic418967fa.accept_10_2_7_9_1_783 72 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 97 279 (accept_3_5 71 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 97 279
  (Polychromatic418967fa.accept_12_9_1_3_1_350 69 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 97 279 (accept_3_5 68 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67
  97 279 (Polychromatic418967fa.accept_19_10_2_13_1_9183 67 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 97 279 (accept_3_5 65 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 97 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 97 279
  (Polychromatic418967fa.accept_19_6_2_13_1_4945 63 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 97 279 (accept_3_5 62 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  97 279 (Polychromatic418967fa.accept_15_1_7_9_1_20 61 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 97 279 (Polychromatic418967fa.accept_18_6_7_9_1_4250 60 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 97 279 (accept_3_5 59 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 97 279
  (Polychromatic418967fa.accept_11_2_9_4_1_310 57 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 97 279 (accept_3_5 56 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  97 279 (Polychromatic418967fa.accept_17_4_12_7_1_8771 55 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 97 279 (accept_3_5 53 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 97 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 97 279
  (Polychromatic418967fa.accept_21_9_13_6_1_2285 51 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 97 279 (accept_3_5 50 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  97 279 (Polychromatic418967fa.accept_19_11_2_13_1_4907 49 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 97 279 (Polychromatic418967fa.accept_10_8_7_9_1_425 48 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 97 279 (accept_3_5 47 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 97 279
  (Polychromatic418967fa.accept_12_9_1_3_1_350 45 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 97 279 (accept_3_5 44 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  97 279 (Polychromatic418967fa.accept_15_13_7_9_1_3210 43 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 97 279 (accept_3_5 41 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 97 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 97 279
  (Polychromatic418967fa.accept_17_5_12_7_1_2651 39 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 97 279 (accept_3_5 38 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  97 279 (Polychromatic418967fa.accept_17_3_12_7_1_4949 37 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 97 279 (Polychromatic418967fa.accept_17_2_12_7_1_7429 36 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 97 279 (accept_3_5 35 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 97 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 97 279
  (Polychromatic418967fa.accept_12_9_1_3_1_350 33 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 97 279 (accept_3_5 32 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  97 279 (Polychromatic418967fa.accept_15_1_7_9_1_20 31 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 97 279 (accept_3_5 29 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 97 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 97 279
  (Polychromatic418967fa.accept_19_8_2_13_1_2328 27 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 97 279 (accept_3_5 26 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  97 279 (Polychromatic418967fa.accept_19_6_2_13_1_4945 25 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 97 279 (Polychromatic418967fa.accept_11_2_9_4_1_310 24 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 97 279 (accept_3_5 23 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 97 279
  (Polychromatic418967fa.accept_12_9_1_3_1_350 21 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 97 279 (accept_3_5 20 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  97 279 (Polychromatic418967fa.accept_17_2_12_7_1_7429 19 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 97 279 (accept_3_5 17 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 97 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 97 279
  (Polychromatic418967fa.accept_19_15_2_13_1_10598 15 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 97 279 (accept_3_5 14 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 97 279 (Polychromatic418967fa.accept_11_2_9_4_1_310 13 97 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 97 279 (Polychromatic418967fa.accept_10_2_7_9_1_783 12 97 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 97 279 (accept_3_5 11 97 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 10
  97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 97 279
  (Polychromatic418967fa.accept_12_9_1_3_1_350 9 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 97 279 (accept_3_5 8 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 97
  279 (Polychromatic418967fa.accept_19_7_2_13_1_4935 7 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 97 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 97 279 (accept_3_5 5 97 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 97 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 97 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 97 279
  (Polychromatic418967fa.accept_17_3_12_7_1_4949 3 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 97 279 (accept_3_5 2 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 97
  279 (Polychromatic418967fa.accept_15_1_7_9_1_20 1 97 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 97 279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 96 279 (allA_succ_of_accept 95 96 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 95 96 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 96 279
  (Polychromatic418967fa.accept_13_3_5_6_1_3192 94 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 93 96 279 3 31 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 92 96 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 92 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 96 279 (Polychromatic418967fa.accept_15_1_6_9_1_254 91 96 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 96 279 3 30 32 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 96 279
  (Polychromatic418967fa.accept_11_1_8_4_1_717 89 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 96 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 88 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 96 279 3 29 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 96 279 (Polychromatic418967fa.accept_15_11_6_9_1_3236
  86 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 96 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 85 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 96 279 3 28 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 83 96 279 (Polychromatic418967fa.accept_10_3_6_9_1_779 83 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 96 279 (Polychromatic418967fa.accept_13_4_5_6_1_3201 82 96 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 96 279 3 27 32 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 96 279
  (Polychromatic418967fa.accept_18_8_6_9_1_5576 80 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 96 279 (Polychromatic418967fa.accept_13_1_5_6_1_1048 79 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 96 279 3 26 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 96 279 (Polychromatic418967fa.accept_13_12_5_6_1_1050
  77 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 96 279
  (Polychromatic418967fa.accept_13_11_5_6_1_519 76 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 96 279 3 25 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 74 96 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 74 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 96 279 (Polychromatic418967fa.accept_10_3_6_9_1_779 73 96 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 96 279 3 24 32 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 96 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 71 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 96 279 (Polychromatic418967fa.accept_20_10_16_19_1_5674 70 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 96 279 3 23 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 96 279 (Polychromatic418967fa.accept_13_3_5_6_1_3192
  68 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 96 279
  (Polychromatic418967fa.accept_7_4_5_6_1_344 67 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 96 279 3 22 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 65 96 279 (Polychromatic418967fa.accept_10_5_6_9_1_2235 65 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 96 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 64 96 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 96 279 3 21 32 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 96 279
  (Polychromatic418967fa.accept_11_7_8_4_1_718 62 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 96 279 (Polychromatic418967fa.accept_15_1_6_9_1_254 61 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 96 279 3 20 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 96 279 (Polychromatic418967fa.accept_15_14_6_9_1_2274
  59 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 96 279
  (Polychromatic418967fa.accept_21_16_12_6_1_8274 58 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 96 279 3 19 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 56 96 279 (Polychromatic418967fa.accept_11_1_8_4_1_717 56 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 96 279 (Polychromatic418967fa.accept_10_5_6_9_1_2235 55 96 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 96 279 3 18 32 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 96 279
  (Polychromatic418967fa.accept_7_4_5_6_1_344 53 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 96 279 (Polychromatic418967fa.accept_17_1_11_7_1_4962 52 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 96 279 3 17 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 96 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 50
  96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 96 279
  (Polychromatic418967fa.accept_13_10_5_6_1_1671 49 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 96 279 3 16 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 96 279 (Polychromatic418967fa.accept_17_13_11_7_1_4961 47 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 96 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 46 96 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 96 279 3 15 32 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 96 279
  (Polychromatic418967fa.accept_15_14_6_9_1_2274 44 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 96 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 43 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 96 279 3 14 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 96 279 (Polychromatic418967fa.accept_15_11_6_9_1_3236
  41 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 96 279
  (Polychromatic418967fa.accept_11_7_8_4_1_718 40 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 96 279 3 13 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 96 279 (Polychromatic418967fa.accept_13_12_5_6_1_1050 38 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 96 279 (Polychromatic418967fa.accept_13_11_5_6_1_519 37 96 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 96 279 3 12 32 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 96 279
  (Polychromatic418967fa.accept_10_5_6_9_1_2235 35 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 96 279 (Polychromatic418967fa.accept_11_1_8_4_1_717 34 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 96 279 3 11 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 96 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 32
  96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 96 279
  (Polychromatic418967fa.accept_15_1_6_9_1_254 31 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 96 279 3 10 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 96 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 29 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 96 279 (Polychromatic418967fa.accept_21_7_12_6_1_3624 28 96
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 96 279 3 9 32 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 96 279
  (Polychromatic418967fa.accept_15_11_6_9_1_3236 26 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 96 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 25 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 96 279 3 8 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 96 279 (Polychromatic418967fa.accept_10_3_6_9_1_779 23 96 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 96 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 22 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 96 279 3 7 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 96 279 (Polychromatic418967fa.accept_14_6_12_13_1_3180 20 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 96 279 (Polychromatic418967fa.accept_15_4_6_9_1_2269 19 96 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 96 279 3 6 32 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 96 279
  (Polychromatic418967fa.accept_13_4_5_6_1_3201 17 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 96 279 (Polychromatic418967fa.accept_13_3_5_6_1_3192 16 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 96 279 3 5 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 96 279 (Polychromatic418967fa.accept_13_1_5_6_1_1048 14 96 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 96 279
  (Polychromatic418967fa.accept_10_3_6_9_1_779 13 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 96 279 3 4 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 96 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 11 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 96 279 (Polychromatic418967fa.accept_13_10_5_6_1_1671 10 96
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 96 279 3 3 32 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 96 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 8 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 96 279 (Polychromatic418967fa.accept_11_7_8_4_1_718 7 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 96 279 3 2 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 96 279 (Polychromatic418967fa.accept_10_5_6_9_1_2235 5 96 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 96 279
  (Polychromatic418967fa.accept_7_4_5_6_1_344 4 96 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 96 279 3 1 32 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 96 279 (Polychromatic418967fa.accept_18_2_6_9_1_1032 2 96 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 96 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 1 96 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 96
  279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 95 279
  (allA_succ_of_accept 94 95 279 (accept_3_4 94 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93
  95 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 93 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 92 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 95 279 (accept_3_4 91 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 95 279 (Polychromatic418967fa.accept_20_10_15_19_1_12983 90 95 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 95 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 89 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 95 279 (accept_3_4 88 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87
  95 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 87 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 86 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 95 279 (accept_3_4 85 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 95 279 (Polychromatic418967fa.accept_10_4_5_9_1_1231 84 95 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 95 279
  (Polychromatic418967fa.accept_13_5_4_6_1_2371 83 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 95 279 (accept_3_4 82 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81
  95 279 (Polychromatic418967fa.accept_10_1_5_9_1_157 81 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 80 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 95 279 (accept_3_4 79 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 95 279 (Polychromatic418967fa.accept_15_3_5_9_1_764 78 95 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 95 279
  (Polychromatic418967fa.accept_20_17_15_19_1_12975 77 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 95 279 (accept_3_4 76 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 95 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 75 95 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 74 95 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 95 279 (accept_3_4 73 95 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 95 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 72
  95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 95 279
  (Polychromatic418967fa.accept_10_1_5_9_1_157 71 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 95 279 (accept_3_4 70 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69
  95 279 (Polychromatic418967fa.accept_11_3_7_4_1_1133 69 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 95 279 (accept_3_4 67 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 95 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 66 95 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 95 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 65 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 95 279 (accept_3_4 64 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63
  95 279 (Polychromatic418967fa.accept_11_8_7_4_1_3011 63 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 62 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 95 279 (accept_3_4 61 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 95 279 (Polychromatic418967fa.accept_21_18_11_6_1_8245 60 95 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 95 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 59 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 95 279 (accept_3_4 58 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  95 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 57 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 95 279 (accept_3_4 55 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 95 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 54 95 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 95 279
  (Polychromatic418967fa.accept_22_9_7_15_1_17105 53 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 95 279 (accept_3_4 52 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  95 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 51 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 50 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 95 279 (accept_3_4 49 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 95 279 (Polychromatic418967fa.accept_13_9_4_6_1_1005 48 95 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 95 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 47 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 95 279 (accept_3_4 46 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  95 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 45 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 95 279 (accept_3_4 43 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 95 279 (Polychromatic418967fa.accept_15_12_5_9_1_3234 42 95 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 95 279
  (Polychromatic418967fa.accept_10_1_5_9_1_157 41 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 95 279 (accept_3_4 40 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  95 279 (Polychromatic418967fa.accept_21_18_11_6_1_8245 39 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 38 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 95 279 (accept_3_4 37 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 95 279 (Polychromatic418967fa.accept_10_6_5_9_1_1233 36 95 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 95 279
  (Polychromatic418967fa.accept_13_9_4_6_1_1005 35 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 95 279 (accept_3_4 34 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  95 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 33 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 95 279 (accept_3_4 31 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 95 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 30 95 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 95 279
  (Polychromatic418967fa.accept_15_14_5_9_1_2284 29 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 95 279 (accept_3_4 28 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  95 279 (Polychromatic418967fa.accept_15_12_5_9_1_3234 27 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 95 279 (accept_3_4 25 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 95 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 24 95 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 95 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 23 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 95 279 (accept_3_4 22 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  95 279 (Polychromatic418967fa.accept_10_1_5_9_1_157 21 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 95 279 (accept_3_4 19 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 95 279 (Polychromatic418967fa.accept_13_5_4_6_1_2371 18 95 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 95 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 17 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 95 279 (accept_3_4 16 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  95 279 (Polychromatic418967fa.accept_13_2_4_6_1_2356 15 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 95 279 (accept_3_4 13 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 95 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 12 95 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 95 279
  (Polychromatic418967fa.accept_10_1_5_9_1_157 11 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 95 279 (accept_3_4 10 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  95 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 9 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 95 279 (accept_3_4 7 95 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 95 279 (Polychromatic418967fa.accept_10_6_5_9_1_1233 6 95 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 95 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 5 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 95 279 (accept_3_4 4 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 95
  279 (Polychromatic418967fa.accept_7_3_4_6_1_329 3 95 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 95 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 95 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 95 279 (accept_3_4 1 95 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 95
  279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 94 279
  (allA_succ_of_accept 93 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 93 94 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 94 279 (accept_3_5 92 94 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 91 94 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 91 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 94 279 (Polychromatic418967fa.accept_11_2_6_4_1_3028
  90 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 94 279 (accept_3_5 89
  94 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 94 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 88 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 87 94 279 (Polychromatic418967fa.accept_13_9_3_6_1_1661 87 94 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 94 279 (accept_3_5 86 94 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 85 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 85 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 94 279 (Polychromatic418967fa.accept_16_4_14_7_1_5641
  84 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 94 279 (accept_3_5 83
  94 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 94 279
  (Polychromatic418967fa.accept_23_13_2_3_1_12451 82 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 81 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 81 94 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 94 279 (accept_3_5 80 94 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 94 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 79 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 94 279 (Polychromatic418967fa.accept_10_8_4_9_1_1229
  78 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 94 279 (accept_3_5 77
  94 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 94 279
  (Polychromatic418967fa.accept_22_10_6_15_1_17086 76 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 94 279 (Polychromatic418967fa.accept_10_5_4_9_1_420 75 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 94 279 (accept_3_5 74 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 94 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 94 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 72 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 94 279 (accept_3_5 71 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  94 279 (Polychromatic418967fa.accept_13_5_3_6_1_3278 70 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 94 279 (accept_3_5 68 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 94 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 94 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 94 279
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 66 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 94 279 (accept_3_5 65 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  94 279 (Polychromatic418967fa.accept_20_4_14_19_1_4222 64 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 94 279 (Polychromatic418967fa.accept_10_3_4_9_1_15 63 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 94 279 (accept_3_5 62 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 94 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 94 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 60 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 94 279 (accept_3_5 59 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  94 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 58 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 94 279 (accept_3_5 56 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 94 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 94 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 94 279
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 54 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 94 279 (accept_3_5 53 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  94 279 (Polychromatic418967fa.accept_16_4_14_7_1_5641 52 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 94 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 51 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 94 279 (accept_3_5 50 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 94 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 94 279
  (Polychromatic418967fa.accept_10_8_4_9_1_1229 48 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 94 279 (accept_3_5 47 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  94 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 46 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 94 279 (accept_3_5 44 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 94 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 94 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 94 279
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 42 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 94 279 (accept_3_5 41 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  94 279 (Polychromatic418967fa.accept_13_1_3_6_1_158 40 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 94 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 39 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 94 279 (accept_3_5 38 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 94 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 94 279
  (Polychromatic418967fa.accept_13_10_3_6_1_1003 36 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 94 279 (accept_3_5 35 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  94 279 (Polychromatic418967fa.accept_22_12_6_15_1_17104 34 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 94 279 (accept_3_5 32 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 94 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 94 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 94 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 30 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 94 279 (accept_3_5 29 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  94 279 (Polychromatic418967fa.accept_10_8_4_9_1_1229 28 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 94 279 (Polychromatic418967fa.accept_13_1_3_6_1_158 27 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 94 279 (accept_3_5 26 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 94 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 94 279
  (Polychromatic418967fa.accept_11_2_6_4_1_3028 24 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 94 279 (accept_3_5 23 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  94 279 (Polychromatic418967fa.accept_13_9_3_6_1_1661 22 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 94 279 (accept_3_5 20 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 94 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 94 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 94 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 18 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 94 279 (accept_3_5 17 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  94 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 16 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 94 279 (Polychromatic418967fa.accept_10_5_4_9_1_420 15 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 94 279 (accept_3_5 14 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 94 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 94 279
  (Polychromatic418967fa.accept_15_12_4_9_1_3204 12 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 94 279 (accept_3_5 11 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  94 279 (Polychromatic418967fa.accept_13_10_3_6_1_1003 10 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 94 279 (accept_3_5 8 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 94 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 94 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 94 279
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 6 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 94 279 (accept_3_5 5 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 94
  279 (Polychromatic418967fa.accept_7_4_3_6_1_340 4 94 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 94 279 (Polychromatic418967fa.accept_10_3_4_9_1_15 3 94 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 94 279 (accept_3_5 2 94 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 94 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 94 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 94
  279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 93 279
  (allA_succ_of_accept 92 93 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 92 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 93 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 91 93 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 93 279 3 30 31 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 93 279
  (Polychromatic418967fa.accept_12_5_9_3_1_85 89 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 93 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 88 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 93 279 3 29 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 93 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 86
  93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 93 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 85 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 93 279 3 28 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 83 93 279 (Polychromatic418967fa.accept_12_11_9_3_1_792 83 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 93 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 82 93 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 93 279 3 27 31 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 93 279
  (Polychromatic418967fa.accept_7_3_2_6_1_56 80 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 93 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 79 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 93 279 3 26 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 93 279 (Polychromatic418967fa.accept_12_5_9_3_1_85 77
  93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 93 279
  (Polychromatic418967fa.accept_10_6_3_9_1_1207 76 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 93 279 3 25 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 74 93 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 74 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 93 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 73 93 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 93 279 3 24 31 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 93 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 71 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 93 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 93 279 3 23 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 93 279 (Polychromatic418967fa.accept_15_8_3_9_1_4220
  68 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 93 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 67 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 93 279 3 22 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 65 93 279 (Polychromatic418967fa.accept_11_10_5_4_1_711 65 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 93 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 64 93 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 93 279 3 21 31 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 93 279 31 2 3 9 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 93 279
  (Polychromatic418967fa.accept_12_1_9_3_1_370 61 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 93 279 3 20 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 93 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 59 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 93 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 93 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 93 279 3 19 31 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 93 279
  (Polychromatic418967fa.accept_10_6_3_9_1_1207 56 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 93 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 55 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 93 279 3 18 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 93 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 53
  93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 93 279
  (Polychromatic418967fa.accept_7_3_2_6_1_56 52 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 93 279 3 17 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 93 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 50 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 93 279 (Polychromatic418967fa.accept_12_1_9_3_1_370 49 93 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 93 279 3 16 31 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 93 279
  (Polychromatic418967fa.accept_12_11_9_3_1_792 47 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 93 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 93 279 3 15 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 93 279 (Polychromatic418967fa.accept_10_4_3_9_1_1262
  44 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 93 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 43 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 93 279 3 14 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 93 279 (Polychromatic418967fa.accept_12_5_9_3_1_85 41 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 93 279 (Polychromatic418967fa.accept_13_1_2_6_1_515 40 93 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 93 279 3 13 31 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 93 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 38 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 93 279 (Polychromatic418967fa.accept_12_1_9_3_1_370 37 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 93 279 3 12 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 93 279 (Polychromatic418967fa.accept_12_11_9_3_1_792
  35 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 93 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 34 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 93 279 3 11 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 93 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 32 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 31 93 279 31 1 3 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 30 93 279 3 10 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 93 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 29 93 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 93 279
  (Polychromatic418967fa.accept_15_13_3_9_1_1482 28 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 93 279 3 9 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 93 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 93 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 25 93 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 93 279 3 8 31 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 93 279
  (Polychromatic418967fa.accept_12_11_9_3_1_792 23 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 93 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 93 279 3 7 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 93 279 (Polychromatic418967fa.accept_15_5_3_9_1_283 20 93 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 93 279
  (Polychromatic418967fa.accept_12_7_9_3_1_767 19 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 93 279 3 6 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 93 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 17 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 93 279 (Polychromatic418967fa.accept_10_6_3_9_1_1207 16 93 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 93 279 3 5 31 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 93 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 14 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 93 279 (Polychromatic418967fa.accept_12_1_9_3_1_370 13 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 93 279 3 4 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 93 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 11 93 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 93 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 10 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 93 279 3 3 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 93 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 8 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 93 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 7 93 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 93 279 3 2 31 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 93 279
  (Polychromatic418967fa.accept_12_5_9_3_1_85 5 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 93 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 4 93 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 93 279 3 1 31 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 93 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 93 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 93 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 1 93 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 93 279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 92 279 (allA_succ_of_accept 91 92 279 (accept_3_4 91 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 90 92 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 90 92 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 92 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 89 92 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 92 279 (accept_3_4 88 92 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 92 279 (Polychromatic418967fa.accept_10_7_2_9_1_775
  87 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 92 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 86 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 92 279 (accept_3_4 85 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84
  92 279 (Polychromatic418967fa.accept_16_4_12_7_1_4475 84 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 92 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 83 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 92 279 (accept_3_4 82 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 92 279 (Polychromatic418967fa.accept_10_1_2_9_1_152 81 92 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 92 279
  (Polychromatic418967fa.accept_13_2_1_6_1_2365 80 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 92 279 (accept_3_4 79 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78
  92 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 78 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 92 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 77 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 92 279 (accept_3_4 76 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 92 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 75 92 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 92 279
  (Polychromatic418967fa.accept_13_9_1_6_1_510 74 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 92 279 (accept_3_4 73 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72
  92 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 72 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 92 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 92 279 (accept_3_4 70 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 92 279 (Polychromatic418967fa.accept_16_5_12_7_1_3411 69 92 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 92 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 68 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 92 279 (accept_3_4 67 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66
  92 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 66 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 92 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 65 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 92 279 (accept_3_4 64 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 92 279 (Polychromatic418967fa.accept_14_7_8_13_1_3161 63 92 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 92 279
  (Polychromatic418967fa.accept_20_2_12_19_1_11651 62 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 92 279 (accept_3_4 61 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 92 279 (Polychromatic418967fa.accept_13_8_1_6_1_997 60 92 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 92 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 92 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 92 279 (accept_3_4 58 92 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 92 279 (Polychromatic418967fa.accept_10_7_2_9_1_775
  57 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 92 279
  (Polychromatic418967fa.accept_15_11_2_9_1_1480 56 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 92 279 (accept_3_4 55 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  92 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 54 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 92 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 92 279 (accept_3_4 52 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 92 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 51 92 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 92 279
  (Polychromatic418967fa.accept_16_2_12_7_1_3410 50 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 92 279 (accept_3_4 49 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  92 279 (Polychromatic418967fa.accept_13_9_1_6_1_510 48 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 92 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 92 279 (accept_3_4 46 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 92 279 (Polychromatic418967fa.accept_21_3_8_6_1_11345 45 92 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 92 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 44 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 92 279 (accept_3_4 43 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  92 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 42 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 92 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 92 279 (accept_3_4 40 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 92 279 (Polychromatic418967fa.accept_18_3_2_9_1_1013 39 92 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 92 279
  (Polychromatic418967fa.accept_15_8_2_9_1_3200 38 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 92 279 (accept_3_4 37 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  92 279 (Polychromatic418967fa.accept_16_4_12_7_1_4475 36 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 92 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 92 279 (accept_3_4 34 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 92 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 33 92 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 92 279
  (Polychromatic418967fa.accept_22_10_4_15_1_17085 32 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 92 279 (accept_3_4 31 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 92 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 30 92 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 92 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 92 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 92 279 (accept_3_4 28 92 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 92 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 27
  92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 92 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 26 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 92 279 (accept_3_4 25 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  92 279 (Polychromatic418967fa.accept_16_8_12_7_1_2399 24 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 92 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 92 279 (accept_3_4 22 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 92 279 (Polychromatic418967fa.accept_10_1_2_9_1_152 21 92 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 92 279
  (Polychromatic418967fa.accept_13_7_1_6_1_3287 20 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 92 279 (accept_3_4 19 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  92 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 18 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 92 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 92 279 (accept_3_4 16 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 92 279 (Polychromatic418967fa.accept_13_2_1_6_1_2365 15 92 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 92 279
  (Polychromatic418967fa.accept_19_14_16_13_1_3488 14 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 92 279 (accept_3_4 13 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 92 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 12 92 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 92 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 92 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 92 279 (accept_3_4 10 92 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 92 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 9
  92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 92 279
  (Polychromatic418967fa.accept_13_8_1_6_1_997 8 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 92 279 (accept_3_4 7 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 92
  279 (Polychromatic418967fa.accept_12_6_8_3_1_82 6 92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 92 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 92 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 92 279 (accept_3_4 4 92 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 92 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 3 92 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 92 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 2
  92 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 92 279 (accept_3_4 1 92 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 92
  279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 91 279
  (allA_succ_of_accept 90 91 279 (Polychromatic418967fa.accept_14_6_7_13_1_3158 90 91 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 91 279 (accept_3_5 89 91 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 91 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 88 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 91 279 (Polychromatic418967fa.accept_21_3_7_6_1_8299
  87 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 91 279 (accept_3_5 86
  91 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 91 279
  (Polychromatic418967fa.accept_10_5_1_9_1_791 85 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 91 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 84 91 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 91 279 (accept_3_5 83 91 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 91 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 82 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 91 279 (Polychromatic418967fa.accept_12_9_7_3_1_1309
  81 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 91 279 (accept_3_5 80
  91 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 91 279
  (Polychromatic418967fa.accept_16_15_11_7_1_6951 79 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 91 279 (Polychromatic418967fa.accept_10_8_1_9_1_413 78 91 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 91 279 (accept_3_5 77 91 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 91 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 91 279 (Polychromatic418967fa.accept_10_5_1_9_1_791
  75 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 91 279 (accept_3_5 74
  91 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 91 279
  (Polychromatic418967fa.accept_11_7_3_4_1_729 73 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 91 279 (Polychromatic418967fa.accept_10_2_1_9_1_1248 72 91 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 91 279 (accept_3_5 71 91 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 91 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 70 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 91 279 (Polychromatic418967fa.accept_12_9_7_3_1_1309
  69 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 91 279 (accept_3_5 68
  91 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 91 279
  (Polychromatic418967fa.accept_15_7_1_9_1_1500 67 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 91 279 (Polychromatic418967fa.accept_15_6_1_9_1_1476 66 91 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 91 279 (accept_3_5 65 91 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 91 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 91 279
  (Polychromatic418967fa.accept_16_15_11_7_1_6951 63 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 91 279 (accept_3_5 62 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  91 279 (Polychromatic418967fa.accept_19_4_15_13_1_13215 61 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 91 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 60 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 91 279 (accept_3_5 59 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 91 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 58 91 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 91 279
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 57 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 91 279 (accept_3_5 56 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  91 279 (Polychromatic418967fa.accept_10_5_1_9_1_791 55 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 91 279 (Polychromatic418967fa.accept_19_16_15_13_1_1335 54 91 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 91 279 (accept_3_5 53 91 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 91 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 91 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 91 279
  (Polychromatic418967fa.accept_11_7_3_4_1_729 51 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 91 279 (accept_3_5 50 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  91 279 (Polychromatic418967fa.accept_22_5_3_15_1_15707 49 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 91 279 (Polychromatic418967fa.accept_10_8_1_9_1_413 48 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 91 279 (accept_3_5 47 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 91 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 91 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 91 279
  (Polychromatic418967fa.accept_10_5_1_9_1_791 45 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 91 279 (accept_3_5 44 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  91 279 (Polychromatic418967fa.accept_14_1_7_13_1_333 43 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 91 279 (Polychromatic418967fa.accept_10_2_1_9_1_1248 42 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 91 279 (accept_3_5 41 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 91 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 91 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 91 279
  (Polychromatic418967fa.accept_18_3_1_9_1_1929 39 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 91 279 (accept_3_5 38 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  91 279 (Polychromatic418967fa.accept_15_7_1_9_1_1500 37 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 91 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 36 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 91 279 (accept_3_5 35 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 91 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 91 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 91 279
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 33 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 91 279 (accept_3_5 32 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  91 279 (Polychromatic418967fa.accept_16_15_11_7_1_6951 31 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 91 279 (Polychromatic418967fa.accept_17_13_6_7_1_4999 30 91 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 91 279 (accept_3_5 29 91 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 91 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 91 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 91 279
  (Polychromatic418967fa.accept_22_5_3_15_1_15707 27 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 91 279 (accept_3_5 26 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  91 279 (Polychromatic418967fa.accept_10_5_1_9_1_791 25 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 91 279 (Polychromatic418967fa.accept_18_6_1_9_1_5551 24 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 91 279 (accept_3_5 23 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 91 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 91 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 91 279
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 21 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 91 279 (accept_3_5 20 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  91 279 (Polychromatic418967fa.accept_16_3_11_7_1_770 19 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 91 279 (Polychromatic418967fa.accept_10_8_1_9_1_413 18 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 91 279 (accept_3_5 17 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 91 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 91 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 91 279
  (Polychromatic418967fa.accept_10_5_1_9_1_791 15 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 91 279 (accept_3_5 14 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  91 279 (Polychromatic418967fa.accept_17_13_6_7_1_4999 13 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 91 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 12 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 91 279 (accept_3_5 11 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 91 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 91 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 91 279
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 9 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 91 279 (accept_3_5 8 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 91
  279 (Polychromatic418967fa.accept_11_7_3_4_1_729 7 91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 91 279 (Polychromatic418967fa.accept_14_6_7_13_1_3158 6 91 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 91 279 (accept_3_5 5 91 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 91 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 91 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 91 279 (Polychromatic418967fa.accept_16_3_11_7_1_770 3
  91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 91 279 (accept_3_5 2 91 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 91 279 (Polychromatic418967fa.accept_14_1_7_13_1_333 1
  91 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 91
  279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 90 279
  (allA_succ_of_accept 89 90 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 89 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 90 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 88 90 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 90 279 3 29 30 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 90 279
  (Polychromatic418967fa.accept_11_9_2_4_1_707 86 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 90 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 85 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 90 279 3 28 30 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 90 279 (Polychromatic418967fa.accept_11_6_2_4_1_1703
  83 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 90 279
  (Polychromatic418967fa.accept_12_10_6_3_1_786 82 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 90 279 9 9 10 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 80 90 279 (Polychromatic418967fa.accept_12_8_6_3_1_366 80 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 90 279 (Polychromatic418967fa.accept_17_11_5_7_1_6177 79 90
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 90 279 3 26 30 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 90 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 77 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 90 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 76 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 90 279 3 25 30 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 90 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 74
  90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 90 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 73 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 90 279 9 8 10 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 90 279 (Polychromatic418967fa.accept_20_11_10_19_1_8714 71 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 90 279 (Polychromatic418967fa.accept_12_10_6_3_1_786 70 90 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 90 279 3 23 30 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 90 279
  (Polychromatic418967fa.accept_12_8_6_3_1_366 68 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 90 279 (Polychromatic418967fa.accept_13_2_12_6_1_2394 67 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 90 279 3 22 30 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 90 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 65 90
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 90 279
  (Polychromatic418967fa.accept_11_9_2_4_1_707 64 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 90 279 9 7 10 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 90 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 62 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 90 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 90 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 90 279 3 20 30 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 90 279
  (Polychromatic418967fa.accept_13_7_12_6_1_1039 59 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 90 279 (Polychromatic418967fa.accept_12_10_6_3_1_786 58 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 90 279 3 19 30 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 90 279 (Polychromatic418967fa.accept_12_8_6_3_1_366 56
  90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 90 279
  (Polychromatic418967fa.accept_20_15_10_19_1_10068 55 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 54 90 279 9 6 10 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 90 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 90 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 90 279 (Polychromatic418967fa.accept_12_4_6_3_1_332
  52 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 90 279 3 17 30 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 90 279
  (Polychromatic418967fa.accept_11_6_2_4_1_1703 50 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 90 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 90 279 3 16 30 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 90 279 (Polychromatic418967fa.accept_14_5_6_13_1_3145
  47 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 90 279
  (Polychromatic418967fa.accept_12_10_6_3_1_786 46 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 90 279 9 5 10 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 90 279 (Polychromatic418967fa.accept_12_8_6_3_1_366 44 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 90 279 (Polychromatic418967fa.accept_17_9_5_7_1_3802 43 90 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 90 279 3 14 30 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 90 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 41 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 90 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 40 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 90 279 3 13 30 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 90 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 38
  90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 90 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 37 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 90 279 9 4 10 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 90 279 (Polychromatic418967fa.accept_14_7_6_13_1_4111 35 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 90 279 (Polychromatic418967fa.accept_12_10_6_3_1_786 34 90 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 90 279 3 11 30 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 90 279
  (Polychromatic418967fa.accept_12_8_6_3_1_366 32 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 90 279 (Polychromatic418967fa.accept_11_9_2_4_1_707 31 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 90 279 3 10 30 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 90 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 90
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 90 279
  (Polychromatic418967fa.accept_11_6_2_4_1_1703 28 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 90 279 9 3 10 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 90 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 26 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 90 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 90 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 90 279 3 8 30 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 90 279
  (Polychromatic418967fa.accept_13_10_12_6_1_991 23 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 90 279 (Polychromatic418967fa.accept_12_10_6_3_1_786 22 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 90 279 3 7 30 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 90 279 (Polychromatic418967fa.accept_11_9_2_4_1_707 20 90 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 90 279
  (Polychromatic418967fa.accept_14_5_6_13_1_3145 19 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 90 279 9 2 10 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 90 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 90 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 16 90 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 90 279 3 5 30 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 90 279
  (Polychromatic418967fa.accept_12_2_6_3_1_331 14 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 90 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 90 279 3 4 30 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 90 279 (Polychromatic418967fa.accept_17_11_5_7_1_6177 11 90 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 90 279
  (Polychromatic418967fa.accept_12_10_6_3_1_786 10 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 90 279 9 1 10 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 90 279 (Polychromatic418967fa.accept_12_8_6_3_1_366 8 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 90 279 (Polychromatic418967fa.accept_13_7_12_6_1_1039 7 90 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 90 279 3 2 30 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 90 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 5 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 90 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 4 90 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 90 279 3 1 30 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 90 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 2 90 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 90 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 1 90 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 90 279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  89 279 (allA_succ_of_accept 88 89 279 (accept_3_4 88 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 87 89 279 (Polychromatic418967fa.accept_15_12_14_9_1_778 87 89 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 89 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 86 89 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 89 279 (accept_3_4 85 89 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 89 279
  (Polychromatic418967fa.accept_18_12_17_9_1_5513 84 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 89 279 (Polychromatic418967fa.accept_13_5_11_6_1_505 83 89 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 89 279 (accept_3_4 82 89 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 89 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 81 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 89 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 80
  89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 89 279 (accept_3_4 79 89
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 89 279 (Polychromatic418967fa.accept_4_2_1_3_1_27
  78 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 89 279
  (Polychromatic418967fa.accept_16_13_9_7_1_4532 77 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 89 279 (accept_3_4 76 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75
  89 279 (Polychromatic418967fa.accept_21_12_5_6_1_14177 75 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 89 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 74 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 89 279 (accept_3_4 73 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 89 279 (Polychromatic418967fa.accept_15_12_14_9_1_778 72 89 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 89 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 71 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 89 279 (accept_3_4 70 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69
  89 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 69 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 89 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 89 279 (accept_3_4 67 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 89 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 89 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 89 279
  (Polychromatic418967fa.accept_15_5_14_9_1_274 65 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 89 279 (accept_3_4 64 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63
  89 279 (Polychromatic418967fa.accept_11_8_1_4_1_2318 63 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 89 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 62 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 89 279 (accept_3_4 61 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 89 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 60 89 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 89 279
  (Polychromatic418967fa.accept_17_8_4_7_1_7442 59 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 89 279 (accept_3_4 58 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  89 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 57 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 89 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 89 279 (accept_3_4 55 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 89 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 89 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 89 279
  (Polychromatic418967fa.accept_7_4_5_6_1_344 53 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 89 279 (accept_3_4 52 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  89 279 (Polychromatic418967fa.accept_15_6_14_9_1_1471 51 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 89 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 50 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 89 279 (accept_3_4 49 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 89 279 (Polychromatic418967fa.accept_14_6_5_13_1_367 48 89 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 89 279
  (Polychromatic418967fa.accept_13_8_11_6_1_1035 47 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 89 279 (accept_3_4 46 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  89 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 45 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 89 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 89 279 (accept_3_4 43 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 89 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 89 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 89 279
  (Polychromatic418967fa.accept_11_8_1_4_1_2318 41 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 89 279 (accept_3_4 40 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  89 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 39 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 89 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 89 279 (accept_3_4 37 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 89 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 36 89 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 89 279
  (Polychromatic418967fa.accept_15_5_14_9_1_274 35 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 89 279 (accept_3_4 34 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  89 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 33 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 89 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 89 279 (accept_3_4 31 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 89 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 89 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 89 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 29 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 89 279 (accept_3_4 28 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  89 279 (Polychromatic418967fa.accept_15_12_14_9_1_778 27 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 89 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 89 279 (accept_3_4 25 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 89 279 (Polychromatic418967fa.accept_16_8_9_7_1_768 24 89 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 89 279
  (Polychromatic418967fa.accept_15_8_14_9_1_4216 23 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 89 279 (accept_3_4 22 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  89 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 21 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 89 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 89 279 (accept_3_4 19 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 89 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 89 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 89 279
  (Polychromatic418967fa.accept_13_4_11_6_1_1033 17 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 89 279 (accept_3_4 16 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  89 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 15 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 89 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 89 279 (accept_3_4 13 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 89 279 (Polychromatic418967fa.accept_15_12_14_9_1_778 12 89 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 89 279
  (Polychromatic418967fa.accept_7_4_5_6_1_344 11 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 89 279 (accept_3_4 10 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  89 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 9 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 89 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 89 279 (accept_3_4 7 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 89 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 89 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 89 279
  (Polychromatic418967fa.accept_13_5_11_6_1_505 5 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 89 279 (accept_3_4 4 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 89
  279 (Polychromatic418967fa.accept_16_3_9_7_1_6842 3 89 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 89 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 89 279 (accept_3_4 1 89 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 89
  279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 88 279
  (allA_succ_of_accept 87 88 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 87 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 88 279 (accept_3_5 86 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 85 88 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 85 88 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 88 279 (Polychromatic418967fa.accept_10_4_8_9_1_784
  84 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 88 279 (accept_3_5 83
  88 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 88 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 82 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 81 88 279 (Polychromatic418967fa.accept_10_1_8_9_1_787 81 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 88 279 (accept_3_5 80 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 88 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 79 88 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 88 279 (Polychromatic418967fa.accept_12_6_4_3_1_361
  78 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 88 279 (accept_3_5 77
  88 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 88 279
  (Polychromatic418967fa.accept_16_12_8_7_1_4530 76 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 88 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 75 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 88 279 (accept_3_5 74 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 88 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 88 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 88 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 72
  88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 88 279 (accept_3_5 71 88
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 88 279
  (Polychromatic418967fa.accept_13_5_10_6_1_2361 70 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 69 88 279 (Polychromatic418967fa.accept_13_4_10_6_1_989 69 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 88 279 (accept_3_5 68 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 88 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 88 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 88 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 66
  88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 88 279 (accept_3_5 65 88
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 88 279
  (Polychromatic418967fa.accept_10_4_8_9_1_784 64 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 88 279 (Polychromatic418967fa.accept_15_3_13_9_1_3196 63 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 88 279 (accept_3_5 62 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 88 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 88 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 88 279 (Polychromatic418967fa.accept_16_12_8_7_1_4530
  60 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 88 279 (accept_3_5 59
  88 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 88 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 58 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 88 279 (Polychromatic418967fa.accept_10_7_8_9_1_785 57 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 88 279 (accept_3_5 56 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 88 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 88 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 88 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 54
  88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 88 279 (accept_3_5 53 88
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 88 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 52 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 88 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 51 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 88 279 (accept_3_5 50 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 88 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 88 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 88 279 (Polychromatic418967fa.accept_13_9_10_6_1_1028
  48 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 88 279 (accept_3_5 47
  88 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 88 279
  (Polychromatic418967fa.accept_17_12_3_7_1_7410 46 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 88 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 45 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 88 279 (accept_3_5 44 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 88 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 88 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 88 279 (Polychromatic418967fa.accept_12_6_4_3_1_361
  42 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 88 279 (accept_3_5 41
  88 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 88 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 40 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 88 279 (Polychromatic418967fa.accept_19_1_12_13_1_6279 39 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 88 279 (accept_3_5 38 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 88 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 88 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 88 279 (Polychromatic418967fa.accept_16_4_8_7_1_3396
  36 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 88 279 (accept_3_5 35
  88 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 88 279
  (Polychromatic418967fa.accept_10_4_8_9_1_784 34 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 88 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 33 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 88 279 (accept_3_5 32 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 88 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 88 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 88 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 30
  88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 88 279 (accept_3_5 29 88
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 88 279
  (Polychromatic418967fa.accept_13_2_10_6_1_1676 28 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 88 279 (Polychromatic418967fa.accept_10_7_8_9_1_785 27 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 88 279 (accept_3_5 26 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 88 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 88 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 88 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 24
  88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 88 279 (accept_3_5 23 88
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 88 279
  (Polychromatic418967fa.accept_13_9_10_6_1_1028 22 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 88 279 (Polychromatic418967fa.accept_10_1_8_9_1_787 21 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 88 279 (accept_3_5 20 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 88 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 88 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 88 279 (Polychromatic418967fa.accept_12_6_4_3_1_361
  18 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 88 279 (accept_3_5 17
  88 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 88 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 16 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 88 279 (Polychromatic418967fa.accept_13_2_10_6_1_1676 15 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 88 279 (accept_3_5 14 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 88 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 88 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 88 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 12
  88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 88 279 (accept_3_5 11 88
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 88 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 10 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 88 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 9 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 88 279 (accept_3_5 8 88 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 7 88 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 88 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 88 279 (Polychromatic418967fa.accept_12_6_4_3_1_361 6
  88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 88 279 (accept_3_5 5 88 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 88 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 4
  88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 88 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 3 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 88 279 (accept_3_5 2 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 88
  279 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 88 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 88 279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 87
  279 (allA_succ_of_accept 86 87 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 86 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 87 279 (Polychromatic418967fa.accept_13_7_9_6_1_148 85 87 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 87 279 3 28 29 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 87 279
  (Polychromatic418967fa.accept_17_15_2_7_1_7389 83 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 87 279 (Polychromatic418967fa.accept_10_2_7_9_1_783 82 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 87 279 3 27 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 87 279 (Polychromatic418967fa.accept_13_2_9_6_1_501 80
  87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 87 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 79 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 87 279 3 26 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 77 87 279 (Polychromatic418967fa.accept_17_9_2_7_1_2689 77 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 87 279 (Polychromatic418967fa.accept_18_4_15_9_1_6882 76 87
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 87 279 3 25 29 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 87 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 74 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 87 279 (Polychromatic418967fa.accept_19_16_11_13_1_4944 73 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 87 279 3 24 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 87 279 (Polychromatic418967fa.accept_11_5_10_4_1_1157
  71 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 87 279
  (Polychromatic418967fa.accept_15_10_12_9_1_776 70 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 87 279 3 23 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 68 87 279 (Polychromatic418967fa.accept_10_8_7_9_1_425 68 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 87 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 67 87 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 87 279 3 22 29 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 87 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 65 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 87 279 (Polychromatic418967fa.accept_15_4_12_9_1_773 64 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 87 279 3 21 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 87 279 (Polychromatic418967fa.accept_10_2_7_9_1_783 62
  87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 87 279
  (Polychromatic418967fa.accept_21_19_3_6_1_2281 61 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 87 279 3 20 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 87 279 (Polychromatic418967fa.accept_13_7_9_6_1_148 59 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 87 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 58 87 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 87 279 3 19 29 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 87 279
  (Polychromatic418967fa.accept_13_4_9_6_1_2376 56 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 87 279 (Polychromatic418967fa.accept_13_3_9_6_1_502 55 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 87 279 3 18 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 87 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 53
  87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 87 279
  (Polychromatic418967fa.accept_10_2_7_9_1_783 52 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 87 279 3 17 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 87 279 (Polychromatic418967fa.accept_15_5_12_9_1_2253 50 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 87 279 (Polychromatic418967fa.accept_11_5_10_4_1_1157 49 87
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 87 279 3 16 29 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 87 279
  (Polychromatic418967fa.accept_17_13_2_7_1_6122 47 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 87 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 46 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 87 279 3 15 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 87 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 44 87
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 87 279
  (Polychromatic418967fa.accept_13_4_9_6_1_2376 43 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 87 279 3 14 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 87 279 (Polychromatic418967fa.accept_13_2_9_6_1_501 41 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 87 279 (Polychromatic418967fa.accept_13_1_9_6_1_146 40 87 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 87 279 3 13 29 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 87 279
  (Polychromatic418967fa.accept_10_8_7_9_1_425 38 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 87 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 37 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 87 279 3 12 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 87 279 (Polychromatic418967fa.accept_15_5_12_9_1_2253
  35 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 87 279
  (Polychromatic418967fa.accept_15_4_12_9_1_773 34 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 87 279 3 11 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 87 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 32 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 87 279 (Polychromatic418967fa.accept_19_12_11_13_1_4885 31 87
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 87 279 3 10 29 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 87 279
  (Polychromatic418967fa.accept_13_3_9_6_1_502 29 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 87 279 (Polychromatic418967fa.accept_10_8_7_9_1_425 28 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 87 279 3 9 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 87 279 (Polychromatic418967fa.accept_17_9_2_7_1_2689 26 87 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 87 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 25 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 87 279 3 8 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 87 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 23 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 87 279 (Polychromatic418967fa.accept_10_2_7_9_1_783 22 87 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 87 279 3 7 29 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 87 279
  (Polychromatic418967fa.accept_13_7_9_6_1_148 20 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 87 279 (Polychromatic418967fa.accept_15_4_12_9_1_773 19 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 87 279 3 6 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 87 279 (Polychromatic418967fa.accept_13_4_9_6_1_2376 17 87 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 87 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 16 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 87 279 3 5 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 87 279 (Polychromatic418967fa.accept_13_1_9_6_1_146 14 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 87 279 (Polychromatic418967fa.accept_17_13_2_7_1_6122 13 87
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 87 279 3 4 29 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 87 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 11 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 87 279 (Polychromatic418967fa.accept_13_10_9_6_1_1026 10 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 87 279 3 3 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 87 279 (Polychromatic418967fa.accept_10_8_7_9_1_425 8 87 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 87 279
  (Polychromatic418967fa.accept_13_7_9_6_1_148 7 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 87 279 3 2 29 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 87 279 (Polychromatic418967fa.accept_11_5_10_4_1_1157 5 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 87 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 4 87 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 87 279 3 1 29 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 87 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 2 87 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 87 279 (Polychromatic418967fa.accept_13_1_9_6_1_146 1 87 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 87
  279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 86 279
  (allA_succ_of_accept 85 86 279 (accept_3_4 85 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84
  86 279 (Polychromatic418967fa.accept_26_6_8_19_1_17103 84 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 86 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 83 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 86 279 (accept_3_4 82 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 86 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 81 86 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 86 279
  (Polychromatic418967fa.accept_7_3_2_6_1_56 80 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 86 279 (accept_3_4 79 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78
  86 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 78 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 86 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 77 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 86 279 (accept_3_4 76 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 86 279 (Polychromatic418967fa.accept_10_5_6_9_1_2235 75 86 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 86 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 74 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 86 279 (accept_3_4 73 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72
  86 279 (Polychromatic418967fa.accept_21_9_2_6_1_12807 72 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 86 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 86 279 (accept_3_4 70 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 86 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 86 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 86 279
  (Polychromatic418967fa.accept_11_2_9_4_1_310 68 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 86 279 (accept_3_4 67 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66
  86 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 66 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 86 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 65 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 86 279 (accept_3_4 64 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 86 279 (Polychromatic418967fa.accept_10_3_6_9_1_779 63 86 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 86 279
  (Polychromatic418967fa.accept_15_2_11_9_1_263 62 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 86 279 (accept_3_4 61 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60
  86 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 60 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 86 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 86 279 (accept_3_4 58 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 86 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 86 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 86 279
  (Polychromatic418967fa.accept_21_14_2_6_1_11341 56 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 86 279 (accept_3_4 55 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  86 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 54 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 86 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 86 279 (accept_3_4 52 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 86 279 (Polychromatic418967fa.accept_15_6_11_9_1_3215 51 86 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 86 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 50 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 86 279 (accept_3_4 49 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  86 279 (Polychromatic418967fa.accept_22_4_20_15_1_7892 48 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 86 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 86 279 (accept_3_4 46 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 86 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 86 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 86 279
  (Polychromatic418967fa.accept_17_10_1_7_1_4954 44 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 86 279 (accept_3_4 43 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  86 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 42 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 86 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 86 279 (accept_3_4 40 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 86 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 39 86 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 86 279
  (Polychromatic418967fa.accept_7_3_2_6_1_56 38 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 86 279 (accept_3_4 37 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  86 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 36 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 86 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 86 279 (accept_3_4 34 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 86 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 86 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 86 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 32 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 86 279 (accept_3_4 31 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  86 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 30 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 86 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 86 279 (accept_3_4 28 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 86 279 (Polychromatic418967fa.accept_13_1_8_6_1_1016 27 86 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 86 279
  (Polychromatic418967fa.accept_22_4_20_15_1_7892 26 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 86 279 (accept_3_4 25 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  86 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 24 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 86 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 86 279 (accept_3_4 22 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 86 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 86 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 86 279
  (Polychromatic418967fa.accept_15_5_11_9_1_4276 20 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 86 279 (accept_3_4 19 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  86 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 18 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 86 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 86 279 (accept_3_4 16 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 86 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 15 86 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 86 279
  (Polychromatic418967fa.accept_13_1_8_6_1_1016 14 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 86 279 (accept_3_4 13 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  86 279 (Polychromatic418967fa.accept_21_12_2_6_1_8230 12 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 86 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 86 279 (accept_3_4 10 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 86 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 86 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 86 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 8 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 86 279 (accept_3_4 7 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 86
  279 (Polychromatic418967fa.accept_12_6_2_3_1_354 6 86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 86 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 86 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 86 279 (accept_3_4 4 86 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 86 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 3 86 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 86 279 (Polychromatic418967fa.accept_11_2_9_4_1_310 2
  86 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 86 279 (accept_3_4 1 86 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 86
  279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 85 279
  (allA_succ_of_accept 84 85 279 (Polychromatic418967fa.accept_10_4_5_9_1_1231 84 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 85 279 (accept_3_5 83 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 85 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 82 85 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 85 279 (Polychromatic418967fa.accept_10_1_5_9_1_157
  81 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 85 279 (accept_3_5 80
  85 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 85 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 79 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 85 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 78 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 85 279 (accept_3_5 77 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 85 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 85 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 85 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 75
  85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 85 279 (accept_3_5 74 85
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 85 279
  (Polychromatic418967fa.accept_11_7_8_4_1_718 73 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 85 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 72 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 85 279 (accept_3_5 71 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 85 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 85 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 85 279 (Polychromatic418967fa.accept_12_9_1_3_1_350
  69 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 85 279 (accept_3_5 68
  85 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 85 279
  (Polychromatic418967fa.accept_11_1_8_4_1_717 67 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 85 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 85 279 (accept_3_5 65 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 85 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 85 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 85 279 (Polychromatic418967fa.accept_14_7_1_13_1_357
  63 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 85 279 (accept_3_5 62
  85 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 85 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 61 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 85 279 (Polychromatic418967fa.accept_16_12_5_7_1_2360 60 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 85 279 (accept_3_5 59 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 85 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 85 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 85 279 (Polychromatic418967fa.accept_12_9_1_3_1_350
  57 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 85 279 (accept_3_5 56
  85 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 85 279
  (Polychromatic418967fa.accept_19_17_9_13_1_6325 55 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 85 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 85 279 (accept_3_5 53 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 85 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 85 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 85 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 51
  85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 85 279 (accept_3_5 50 85
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 85 279
  (Polychromatic418967fa.accept_14_7_1_13_1_357 49 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 85 279 (Polychromatic418967fa.accept_13_9_7_6_1_1673 48 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 85 279 (accept_3_5 47 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 85 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 85 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 85 279 (Polychromatic418967fa.accept_11_1_8_4_1_717
  45 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 85 279 (accept_3_5 44
  85 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 85 279
  (Polychromatic418967fa.accept_13_4_7_6_1_2359 43 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 85 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 85 279 (accept_3_5 41 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 85 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 85 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 85 279 (Polychromatic418967fa.accept_18_3_13_9_1_4260
  39 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 85 279 (accept_3_5 38
  85 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 85 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 37 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 85 279 (Polychromatic418967fa.accept_10_6_5_9_1_1233 36 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 85 279 (accept_3_5 35 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 85 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 85 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 85 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 33
  85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 85 279 (accept_3_5 32 85
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 85 279
  (Polychromatic418967fa.accept_10_1_5_9_1_157 31 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 85 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 85 279 (accept_3_5 29 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 85 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 85 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 85 279 (Polychromatic418967fa.accept_13_1_7_6_1_142
  27 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 85 279 (accept_3_5 26
  85 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 85 279
  (Polychromatic418967fa.accept_13_12_7_6_1_1015 25 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 85 279 (Polychromatic418967fa.accept_10_4_5_9_1_1231 24 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 85 279 (accept_3_5 23 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 85 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 85 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 85 279 (Polychromatic418967fa.accept_10_1_5_9_1_157
  21 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 85 279 (accept_3_5 20
  85 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 85 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 19 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 85 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 85 279 (accept_3_5 17 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 85 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 85 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 85 279
  (Polychromatic418967fa.accept_19_15_9_13_1_4838 15 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 85 279 (accept_3_5 14 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  85 279 (Polychromatic418967fa.accept_20_13_5_19_1_10110 13 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 85 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 12 85 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 85 279 (accept_3_5 11 85 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 85 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 85 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 85 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 9 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 85 279 (accept_3_5 8 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 85
  279 (Polychromatic418967fa.accept_11_7_8_4_1_718 7 85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 85 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 85 279 (accept_3_5 5 85 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 85 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 85 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 85 279 (Polychromatic418967fa.accept_15_3_10_9_1_769 3
  85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 85 279 (accept_3_5 2 85 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 85 279 (Polychromatic418967fa.accept_10_1_5_9_1_157 1
  85 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 85
  279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 84 279
  (allA_succ_of_accept 83 84 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 83 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 84 279 (Polychromatic418967fa.accept_18_10_12_9_1_2012 82 84
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 84 279 3 27 28 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 84 279
  (Polychromatic418967fa.accept_11_3_7_4_1_1133 80 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 84 279 (Polychromatic418967fa.accept_19_3_8_13_1_13229 79 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 84 279 3 26 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 84 279 (Polychromatic418967fa.accept_16_13_4_7_1_1537
  77 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 84 279
  (Polychromatic418967fa.accept_16_12_4_7_1_3391 76 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 84 279 3 25 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 74 84 279 (Polychromatic418967fa.accept_11_8_7_4_1_3011 74 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 84 279 (Polychromatic418967fa.accept_10_3_4_9_1_15 73 84 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 84 279 3 24 28 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 84 279
  (Polychromatic418967fa.accept_17_3_16_7_1_5014 71 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 84 279 (Polychromatic418967fa.accept_18_16_12_9_1_5504 70 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 84 279 3 23 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 84 279 (Polychromatic418967fa.accept_10_8_4_9_1_1229
  68 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 84 279
  (Polychromatic418967fa.accept_8_3_4_7_1_475 67 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 84 279 3 22 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 65 84 279 (Polychromatic418967fa.accept_10_5_4_9_1_420 65 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 84 279 (Polychromatic418967fa.accept_18_10_12_9_1_2012 64 84
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 84 279 3 21 28 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 84 279
  (Polychromatic418967fa.accept_16_14_4_7_1_2380 62 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 84 279 (Polychromatic418967fa.accept_16_13_4_7_1_1537 61 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 84 279 3 20 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 84 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 59
  84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 84 279
  (Polychromatic418967fa.accept_10_8_4_9_1_1229 58 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 84 279 3 19 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 56 84 279 (Polychromatic418967fa.accept_16_8_4_7_1_3390 56 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 84 279 (Polychromatic418967fa.accept_10_5_4_9_1_420 55 84 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 84 279 3 18 28 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 84 279
  (Polychromatic418967fa.accept_10_3_4_9_1_15 53 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 84 279 (Polychromatic418967fa.accept_11_8_7_4_1_3011 52 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 84 279 3 17 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 84 279 (Polychromatic418967fa.accept_23_4_15_3_1_15616
  50 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 84 279
  (Polychromatic418967fa.accept_20_9_4_19_1_10052 49 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 84 279 3 16 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 84 279 (Polychromatic418967fa.accept_11_3_7_4_1_1133 47 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 84 279 (Polychromatic418967fa.accept_16_14_4_7_1_2380 46 84
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 84 279 3 15 28 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 84 279
  (Polychromatic418967fa.accept_16_12_4_7_1_3391 44 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 84 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 43 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 84 279 3 14 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 84 279 (Polychromatic418967fa.accept_11_8_7_4_1_3011
  41 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 84 279
  (Polychromatic418967fa.accept_16_8_4_7_1_3390 40 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 84 279 3 13 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 84 279 (Polychromatic418967fa.accept_10_8_4_9_1_1229 38 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 84 279 (Polychromatic418967fa.accept_17_3_16_7_1_5014 37 84
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 84 279 3 12 28 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 84 279
  (Polychromatic418967fa.accept_8_3_4_7_1_475 35 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 84 279 (Polychromatic418967fa.accept_18_16_12_9_1_5504 34 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 84 279 3 11 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 84 279 (Polychromatic418967fa.accept_25_7_9_4_1_17100
  32 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 84 279
  (Polychromatic418967fa.accept_22_9_18_15_1_17102 31 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 30 84 279 3 10 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 84 279 (Polychromatic418967fa.accept_16_13_4_7_1_1537 29 84 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 84 279
  (Polychromatic418967fa.accept_10_8_4_9_1_1229 28 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 84 279 3 9 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 84 279 (Polychromatic418967fa.accept_27_26_3_9_1_17101 26 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 84 279 (Polychromatic418967fa.accept_10_5_4_9_1_420 25 84 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 84 279 3 8 28 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 84 279
  (Polychromatic418967fa.accept_10_3_4_9_1_15 23 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 84 279 (Polychromatic418967fa.accept_18_4_12_9_1_2011 22 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 84 279 3 7 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 84 279 (Polychromatic418967fa.accept_17_3_16_7_1_5014 20 84 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 84 279
  (Polychromatic418967fa.accept_8_3_4_7_1_475 19 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 84 279 3 6 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 84 279 (Polychromatic418967fa.accept_18_17_12_9_1_3031 17 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 84 279 (Polychromatic418967fa.accept_18_16_12_9_1_5504 16 84
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 84 279 3 5 28 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 84 279
  (Polychromatic418967fa.accept_11_3_7_4_1_1133 14 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 84 279 (Polychromatic418967fa.accept_10_3_4_9_1_15 13 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 84 279 3 4 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 84 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 11 84 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 84 279
  (Polychromatic418967fa.accept_17_10_16_7_1_6215 10 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 84 279 3 3 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 84 279 (Polychromatic418967fa.accept_10_8_4_9_1_1229 8 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 84 279 (Polychromatic418967fa.accept_25_7_9_4_1_17100 7 84 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 84 279 3 2 28 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 84 279
  (Polychromatic418967fa.accept_10_5_4_9_1_420 5 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 84 279 (Polychromatic418967fa.accept_18_4_12_9_1_2011 4 84 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 84 279 3 1 28 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 84 279 (Polychromatic418967fa.accept_19_2_8_13_1_9146 2 84 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 84 279
  (Polychromatic418967fa.accept_19_1_8_13_1_4875 1 84 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 84 279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 83 279
  (allA_succ_of_accept 82 83 279 (accept_3_4 82 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81
  83 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 81 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 83 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 80 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 83 279 (accept_3_4 79 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 83 279 (Polychromatic418967fa.accept_15_3_8_9_1_795 78 83 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 83 279
  (Polychromatic418967fa.accept_13_12_5_6_1_1050 77 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 83 279 (accept_3_4 76 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75
  83 279 (Polychromatic418967fa.accept_13_10_5_6_1_1671 75 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 83 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 74 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 83 279 (accept_3_4 73 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 83 279 (Polychromatic418967fa.accept_19_15_7_13_1_11844 72 83 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 83 279
  (Polychromatic418967fa.accept_23_2_14_3_1_17099 71 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 83 279 (accept_3_4 70 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69
  83 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 69 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 83 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 83 279 (accept_3_4 67 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 83 279 (Polychromatic418967fa.accept_10_6_3_9_1_1207 66 83 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 83 279
  (Polychromatic418967fa.accept_21_2_20_6_1_2277 65 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 83 279 (accept_3_4 64 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63
  83 279 (Polychromatic418967fa.accept_13_11_5_6_1_519 63 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 83 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 62 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 83 279 (accept_3_4 61 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 83 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 60 83 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 83 279
  (Polychromatic418967fa.accept_15_14_8_9_1_1452 59 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 83 279 (accept_3_4 58 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  83 279 (Polychromatic418967fa.accept_11_2_6_4_1_3028 57 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 83 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 83 279 (accept_3_4 55 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 83 279 (Polychromatic418967fa.accept_10_4_3_9_1_1262 54 83 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 83 279
  (Polychromatic418967fa.accept_13_1_5_6_1_1048 53 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 83 279 (accept_3_4 52 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  83 279 (Polychromatic418967fa.accept_13_12_5_6_1_1050 51 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 83 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 50 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 83 279 (accept_3_4 49 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 83 279 (Polychromatic418967fa.accept_15_3_8_9_1_795 48 83 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 83 279
  (Polychromatic418967fa.accept_15_2_8_9_1_4294 47 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 83 279 (accept_3_4 46 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  83 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 45 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 83 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 83 279 (accept_3_4 43 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 83 279 (Polychromatic418967fa.accept_13_3_5_6_1_3192 42 83 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 83 279
  (Polychromatic418967fa.accept_16_9_3_7_1_6883 41 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 83 279 (accept_3_4 40 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  83 279 (Polychromatic418967fa.accept_17_5_15_7_1_4992 39 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 83 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 38 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 83 279 (accept_3_4 37 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 83 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 36 83 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 83 279
  (Polychromatic418967fa.accept_11_2_6_4_1_3028 35 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 83 279 (accept_3_4 34 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  83 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 33 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 83 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 83 279 (accept_3_4 31 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 83 279 (Polychromatic418967fa.accept_13_4_5_6_1_3201 30 83 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 83 279
  (Polychromatic418967fa.accept_13_3_5_6_1_3192 29 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 83 279 (accept_3_4 28 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  83 279 (Polychromatic418967fa.accept_13_1_5_6_1_1048 27 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 83 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 83 279 (accept_3_4 25 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 83 279 (Polychromatic418967fa.accept_10_4_3_9_1_1262 24 83 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 83 279
  (Polychromatic418967fa.accept_13_10_5_6_1_1671 23 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 83 279 (accept_3_4 22 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  83 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 21 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 83 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 83 279 (accept_3_4 19 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 83 279 (Polychromatic418967fa.accept_15_3_8_9_1_795 18 83 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 83 279
  (Polychromatic418967fa.accept_13_4_5_6_1_3201 17 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 83 279 (accept_3_4 16 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  83 279 (Polychromatic418967fa.accept_16_15_3_7_1_3389 15 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 83 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 83 279 (accept_3_4 13 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 83 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 12 83 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 83 279
  (Polychromatic418967fa.accept_13_11_5_6_1_519 11 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 83 279 (accept_3_4 10 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  83 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 9 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 83 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 83 279 (accept_3_4 7 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 83 279 (Polychromatic418967fa.accept_10_6_3_9_1_1207 6 83 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 83 279
  (Polychromatic418967fa.accept_17_5_15_7_1_4992 5 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 83 279 (accept_3_4 4 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 83
  279 (Polychromatic418967fa.accept_13_3_5_6_1_3192 3 83 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 83 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 83 279 (accept_3_4 1 83 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 83
  279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 82 279
  (allA_succ_of_accept 81 82 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 81 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 82 279 (accept_3_5 80 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 82 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 79 82 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 82 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 78
  82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 82 279 (accept_3_5 77 82
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 82 279
  (Polychromatic418967fa.accept_11_10_5_4_1_711 76 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 82 279 (Polychromatic418967fa.accept_13_10_4_6_1_3224 75 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 82 279 (accept_3_5 74 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 82 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 82 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 82 279 (Polychromatic418967fa.accept_13_7_4_6_1_3221
  72 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 82 279 (accept_3_5 71
  82 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 82 279
  (Polychromatic418967fa.accept_13_5_4_6_1_2371 70 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 69 82 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 82 279 (accept_3_5 68 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 82 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 82 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 82 279 (Polychromatic418967fa.accept_12_6_10_3_1_1313
  66 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 82 279 (accept_3_5 65
  82 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 82 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 64 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 82 279 (Polychromatic418967fa.accept_13_11_4_6_1_1006 63 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 82 279 (accept_3_5 62 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 82 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 82 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 82 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 60
  82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 82 279 (accept_3_5 59 82
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 82 279
  (Polychromatic418967fa.accept_15_13_7_9_1_3210 58 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 82 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 82 279 (accept_3_5 56 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 82 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 82 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 82 279 (Polychromatic418967fa.accept_11_10_5_4_1_711
  54 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 82 279 (accept_3_5 53
  82 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 82 279
  (Polychromatic418967fa.accept_20_12_2_19_1_4286 52 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 82 279 (Polychromatic418967fa.accept_10_1_2_9_1_152 51 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 82 279 (accept_3_5 50 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 82 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 82 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 82 279 (Polychromatic418967fa.accept_13_9_4_6_1_1005
  48 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 82 279 (accept_3_5 47
  82 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 82 279
  (Polychromatic418967fa.accept_7_4_5_6_1_344 46 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 82 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 82 279 (accept_3_5 44 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 82 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 82 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 82 279 (Polychromatic418967fa.accept_12_6_10_3_1_1313
  42 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 82 279 (accept_3_5 41
  82 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 82 279
  (Polychromatic418967fa.accept_17_6_14_7_1_6115 40 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 82 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 39 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 82 279 (accept_3_5 38 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 82 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 82 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 82 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 36
  82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 82 279 (accept_3_5 35 82
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 82 279
  (Polychromatic418967fa.accept_14_6_12_13_1_3180 34 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 82 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 82 279 (accept_3_5 32 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 82 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 82 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 82 279 (Polychromatic418967fa.accept_12_6_10_3_1_1313
  30 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 82 279 (accept_3_5 29
  82 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 82 279
  (Polychromatic418967fa.accept_13_2_4_6_1_2356 28 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 82 279 (Polychromatic418967fa.accept_10_7_2_9_1_775 27 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 82 279 (accept_3_5 26 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 82 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 82 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 82 279 (Polychromatic418967fa.accept_13_11_4_6_1_1006
  24 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 82 279 (accept_3_5 23
  82 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 82 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 22 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 82 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 82 279 (accept_3_5 20 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 82 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 82 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 82 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 18
  82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 82 279 (accept_3_5 17 82
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 82 279
  (Polychromatic418967fa.accept_15_1_7_9_1_20 16 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 82 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 15 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 82 279 (accept_3_5 14 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 82 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 82 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 82 279 (Polychromatic418967fa.accept_16_12_2_7_1_6853
  12 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 82 279 (accept_3_5 11
  82 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 82 279
  (Polychromatic418967fa.accept_11_10_5_4_1_711 10 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 82 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 82 279 (accept_3_5 8 82 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 7 82 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 82 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 82 279 (Polychromatic418967fa.accept_12_6_10_3_1_1313
  6 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 82 279 (accept_3_5 5 82
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 82 279 (Polychromatic418967fa.accept_7_4_5_6_1_344
  4 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 82 279
  (Polychromatic418967fa.accept_20_3_2_19_1_13000 3 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 82 279 (accept_3_5 2 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 82
  279 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 82 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 82 279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 81 279
  (allA_succ_of_accept 80 81 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 80 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 81 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 79 81 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 81 279 3 26 27 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 81 279
  (Polychromatic418967fa.accept_12_5_9_3_1_85 77 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 81 279 (Polychromatic418967fa.accept_15_1_6_9_1_254 76 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 81 279 3 25 27 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 81 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 74
  81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 81 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 73 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 81 279 9 8 9 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 81 279 (Polychromatic418967fa.accept_12_11_9_3_1_792 71 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 81 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 81 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 81 279 3 23 27 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 81 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 68 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 81 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 67 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 81 279 3 22 27 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 81 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 65
  81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 81 279
  (Polychromatic418967fa.accept_15_4_6_9_1_2269 64 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 81 279 9 7 9 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 81 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 62 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 81 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 61 81 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 81 279 3 20 27 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 81 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 59 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 81 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 81 279 3 19 27 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 81 279 (Polychromatic418967fa.accept_15_11_6_9_1_3236
  56 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 81 279
  (Polychromatic418967fa.accept_10_5_1_9_1_791 55 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 81 279 9 6 9 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 81 279 (Polychromatic418967fa.accept_12_5_9_3_1_85 53 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 81 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 52 81 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 81 279 3 17 27 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 81 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 50 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 81 279 (Polychromatic418967fa.accept_12_1_9_3_1_370 49 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 81 279 3 16 27 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 81 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 47
  81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 81 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 46 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 81 279 9 5 9 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 81 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 44 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 81 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 43 81 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 81 279 3 14 27 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 81 279
  (Polychromatic418967fa.accept_12_5_9_3_1_85 41 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 81 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 40 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 81 279 3 13 27 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 81 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 38
  81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 81 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 37 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 81 279 9 4 9 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 81 279 (Polychromatic418967fa.accept_10_5_1_9_1_791 35 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 81 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 81 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 81 279 3 11 27 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 81 279
  (Polychromatic418967fa.accept_10_2_1_9_1_1248 32 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 81 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 31 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 81 279 3 10 27 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 81 279 (Polychromatic418967fa.accept_12_5_9_3_1_85 29
  81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 81 279
  (Polychromatic418967fa.accept_10_8_1_9_1_413 28 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 81 279 9 3 9 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 81 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 81 279 (Polychromatic418967fa.accept_10_5_1_9_1_791 25 81 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 81 279 3 8 27 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 81 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 23 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 81 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 81 279 3 7 27 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 81 279 (Polychromatic418967fa.accept_21_20_18_6_1_5094 20 81
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 81 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 19 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 81 279 9 2 9 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 81 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 17 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 81 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 16 81 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 81 279 3 5 27 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 81 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 14 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 81 279 (Polychromatic418967fa.accept_12_1_9_3_1_370 13 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 81 279 3 4 27 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 81 279 (Polychromatic418967fa.accept_12_11_9_3_1_792 11 81 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 81 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 10 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 81 279 9 1 9 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 81 279 (Polychromatic418967fa.accept_10_8_1_9_1_413 8 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 81 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 7 81 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 81 279 3 2 27 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 81 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 5 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 81 279 (Polychromatic418967fa.accept_15_4_6_9_1_2269 4 81 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 81 279 3 1 27 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 81 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 81 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 81 279
  (Polychromatic418967fa.accept_12_1_9_3_1_370 1 81 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 81 279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 80 279
  (allA_succ_of_accept 79 80 279 (accept_3_4 79 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78
  80 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 78 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 80 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 77 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 80 279 (accept_3_4 76 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 80 279 (Polychromatic418967fa.accept_13_10_2_6_1_1044 75 80 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 80 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 74 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 80 279 (accept_3_4 73 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72
  80 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 72 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 80 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 80 279 (accept_3_4 70 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 80 279 (Polychromatic418967fa.accept_13_4_2_6_1_1043 69 80 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 80 279
  (Polychromatic418967fa.accept_23_22_11_3_1_10778 68 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 80 279 (accept_3_4 67 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 80 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 66 80 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 80 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 65 80 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 80 279 (accept_3_4 64 80 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 80 279 (Polychromatic418967fa.accept_15_3_5_9_1_764
  63 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 80 279
  (Polychromatic418967fa.accept_11_7_3_4_1_729 62 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 80 279 (accept_3_4 61 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60
  80 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 60 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 80 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 80 279 (accept_3_4 58 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 80 279 (Polychromatic418967fa.accept_15_12_5_9_1_3234 57 80 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 80 279
  (Polychromatic418967fa.accept_13_4_2_6_1_1043 56 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 80 279 (accept_3_4 55 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  80 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 54 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 80 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 80 279 (accept_3_4 52 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 80 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 51 80 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 80 279
  (Polychromatic418967fa.accept_22_6_14_15_1_17098 50 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 80 279 (accept_3_4 49 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 80 279 (Polychromatic418967fa.accept_13_9_2_6_1_514 48 80 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 80 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 80 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 80 279 (accept_3_4 46 80 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 80 279 (Polychromatic418967fa.accept_14_3_10_13_1_339
  45 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 80 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 44 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 80 279 (accept_3_4 43 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  80 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 42 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 80 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 80 279 (accept_3_4 40 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 80 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 39 80 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 80 279
  (Polychromatic418967fa.accept_13_12_2_6_1_2396 38 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 80 279 (accept_3_4 37 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  80 279 (Polychromatic418967fa.accept_13_10_2_6_1_1044 36 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 80 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 80 279 (accept_3_4 34 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 80 279 (Polychromatic418967fa.accept_15_3_5_9_1_764 33 80 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 80 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 32 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 80 279 (accept_3_4 31 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  80 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 30 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 80 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 80 279 (accept_3_4 28 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 80 279 (Polychromatic418967fa.accept_13_1_2_6_1_515 27 80 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 80 279
  (Polychromatic418967fa.accept_15_11_5_9_1_3205 26 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 80 279 (accept_3_4 25 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  80 279 (Polychromatic418967fa.accept_18_6_8_9_1_1960 24 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 80 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 80 279 (accept_3_4 22 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 80 279 (Polychromatic418967fa.accept_13_8_2_6_1_2385 21 80 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 80 279
  (Polychromatic418967fa.accept_17_3_12_7_1_4949 20 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 80 279 (accept_3_4 19 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  80 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 18 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 80 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 80 279 (accept_3_4 16 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 80 279 (Polychromatic418967fa.accept_19_15_4_13_1_4939 15 80 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 80 279
  (Polychromatic418967fa.accept_13_1_2_6_1_515 14 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 80 279 (accept_3_4 13 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  80 279 (Polychromatic418967fa.accept_13_12_2_6_1_2396 12 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 80 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 80 279 (accept_3_4 10 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 80 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 9 80 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 80 279
  (Polychromatic418967fa.accept_13_8_2_6_1_2385 8 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 80 279 (accept_3_4 7 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 80
  279 (Polychromatic418967fa.accept_12_6_8_3_1_82 6 80 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 80 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 80 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 80 279 (accept_3_4 4 80 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 80 279 (Polychromatic418967fa.accept_14_3_10_13_1_339 3 80 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 80 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 2 80
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 80 279 (accept_3_4 1 80 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 80
  279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 79 279
  (allA_succ_of_accept 78 79 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 78 79 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 79 279 (accept_3_5 77 79 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 79 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 79 279 (Polychromatic418967fa.accept_11_9_2_4_1_707
  75 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 79 279 (accept_3_5 74
  79 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 79 279
  (Polychromatic418967fa.accept_7_3_2_6_1_56 73 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 79 279 (Polychromatic418967fa.accept_11_6_2_4_1_1703 72 79 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 79 279 (accept_3_5 71 79 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 79 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 70 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 79 279 (Polychromatic418967fa.accept_12_9_7_3_1_1309
  69 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 79 279 (accept_3_5 68
  79 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 79 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 67 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 79 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 66 79 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 79 279 (accept_3_5 65 79 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 79 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 79 279
  (Polychromatic418967fa.accept_23_17_10_3_1_17097 63 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 79 279 (accept_3_5 62 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 79 279 (Polychromatic418967fa.accept_11_6_2_4_1_1703 61 79 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 79 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 60 79 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 79 279 (accept_3_5 59 79 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 79 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 58
  79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 79 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 57 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 79 279 (accept_3_5 56 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  79 279 (Polychromatic418967fa.accept_13_3_1_6_1_509 55 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 79 279 (Polychromatic418967fa.accept_13_2_1_6_1_2365 54 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 79 279 (accept_3_5 53 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 79 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 79 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 79 279
  (Polychromatic418967fa.accept_15_6_4_9_1_1438 51 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 79 279 (accept_3_5 50 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  79 279 (Polychromatic418967fa.accept_19_11_3_13_1_9178 49 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 79 279 (Polychromatic418967fa.accept_13_9_1_6_1_510 48 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 79 279 (accept_3_5 47 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 79 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 79 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 79 279
  (Polychromatic418967fa.accept_7_3_2_6_1_56 45 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 79 279 (accept_3_5 44 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  79 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 43 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 79 279 (Polychromatic418967fa.accept_11_9_2_4_1_707 42 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 79 279 (accept_3_5 41 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 79 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 79 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 79 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 39 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 79 279 (accept_3_5 38 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  79 279 (Polychromatic418967fa.accept_24_13_7_15_1_12129 37 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 79 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 36 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 79 279 (accept_3_5 35 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 79 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 79 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 79 279
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 33 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 79 279 (accept_3_5 32 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  79 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 31 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 79 279 (Polychromatic418967fa.accept_16_14_15_7_1_5655 30 79 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 79 279 (accept_3_5 29 79 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 79 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 79 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 79 279
  (Polychromatic418967fa.accept_15_12_4_9_1_3204 27 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 79 279 (accept_3_5 26 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  79 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 25 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 79 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 24 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 79 279 (accept_3_5 23 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 79 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 79 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 79 279
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 21 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 79 279 (accept_3_5 20 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  79 279 (Polychromatic418967fa.accept_16_3_15_7_1_3417 19 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 79 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 18 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 79 279 (accept_3_5 17 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 79 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 79 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 79 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 15 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 79 279 (accept_3_5 14 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  79 279 (Polychromatic418967fa.accept_15_13_4_9_1_2283 13 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 79 279 (Polychromatic418967fa.accept_15_12_4_9_1_3204 12 79 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 79 279 (accept_3_5 11 79 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 79 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 79 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 79 279
  (Polychromatic418967fa.accept_11_9_2_4_1_707 9 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 79 279 (accept_3_5 8 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 79
  279 (Polychromatic418967fa.accept_13_7_1_6_1_3287 7 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 79 279 (Polychromatic418967fa.accept_11_6_2_4_1_1703 6 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 79 279 (accept_3_5 5 79 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 79 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 79 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 79 279
  (Polychromatic418967fa.accept_7_3_2_6_1_56 3 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 79 279 (accept_3_5 2 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 79
  279 (Polychromatic418967fa.accept_7_1_2_6_1_55 1 79 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 79 279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 78 279
  (allA_succ_of_accept 77 78 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 77 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 78 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 76 78 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 78 279 3 25 26 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 78 279
  (Polychromatic418967fa.accept_10_4_8_9_1_784 74 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 78 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 78 279 3 24 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 78 279 (Polychromatic418967fa.accept_10_1_8_9_1_787 71
  78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 78 279
  (Polychromatic418967fa.accept_12_10_6_3_1_786 70 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 78 279 3 23 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 68 78 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 68 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 78 279 (Polychromatic418967fa.accept_10_7_8_9_1_785 67 78 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 78 279 3 22 26 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 78 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 65 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 78 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 64 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 78 279 3 21 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 78 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 62
  78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 78 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 61 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 78 279 3 20 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 78 279 (Polychromatic418967fa.accept_21_17_15_6_1_3557 59 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 78 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 58 78 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 78 279 3 19 26 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 78 279
  (Polychromatic418967fa.accept_12_8_6_3_1_366 56 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 78 279 (Polychromatic418967fa.accept_15_10_3_9_1_3285 55 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 78 279 3 18 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 78 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 78
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 78 279
  (Polychromatic418967fa.accept_11_8_1_4_1_2318 52 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 78 279 3 17 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 78 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 50 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 78 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 78 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 78 279 3 16 26 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 78 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 47 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 78 279 (Polychromatic418967fa.accept_12_10_6_3_1_786 46 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 78 279 3 15 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 78 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 44
  78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 78 279
  (Polychromatic418967fa.accept_15_13_3_9_1_1482 43 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 78 279 3 14 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 78 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 78 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 40 78 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 78 279 3 13 26 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 78 279
  (Polychromatic418967fa.accept_12_2_6_3_1_331 38 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 78 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 78 279 3 12 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 78 279 (Polychromatic418967fa.accept_14_7_8_13_1_3161
  35 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 78 279
  (Polychromatic418967fa.accept_10_4_8_9_1_784 34 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 78 279 3 11 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 78 279 (Polychromatic418967fa.accept_12_8_6_3_1_366 32 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 78 279 (Polychromatic418967fa.accept_10_1_8_9_1_787 31 78 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 78 279 3 10 26 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 78 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 29 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 78 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 28 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 78 279 3 9 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 78 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 26 78 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 78 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 25 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 78 279 3 8 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 78 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 23 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 78 279 (Polychromatic418967fa.accept_12_10_6_3_1_786 22 78 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 78 279 3 7 26 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 78 279
  (Polychromatic418967fa.accept_12_8_6_3_1_366 20 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 78 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 19 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 78 279 3 6 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 78 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 78 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 78 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 16 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 78 279 3 5 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 78 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 14 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 78 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 78 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 78 279 3 4 26 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 78 279
  (Polychromatic418967fa.accept_10_1_8_9_1_787 11 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 78 279 (Polychromatic418967fa.accept_12_10_6_3_1_786 10 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 78 279 3 3 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 78 279 (Polychromatic418967fa.accept_11_8_1_4_1_2318 8 78 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 78 279
  (Polychromatic418967fa.accept_10_7_8_9_1_785 7 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 78 279 3 2 26 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 78 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 78 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 4 78 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 78 279 3 1 26 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 78 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 2 78 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 78 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 78 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 78
  279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 77 279
  (allA_succ_of_accept 76 77 279 (accept_3_4 76 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75
  77 279 (Polychromatic418967fa.accept_13_10_12_6_1_991 75 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 77 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 74 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 77 279 (accept_3_4 73 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 77 279 (Polychromatic418967fa.accept_10_2_7_9_1_783 72 77 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 77 279
  (Polychromatic418967fa.accept_14_1_7_13_1_333 71 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 77 279 (accept_3_4 70 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69
  77 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 69 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 77 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 77 279 (accept_3_4 67 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 77 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 77 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 77 279
  (Polychromatic418967fa.accept_19_8_1_13_1_10590 65 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 77 279 (accept_3_4 64 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63
  77 279 (Polychromatic418967fa.accept_23_17_8_3_1_9095 63 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 77 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 62 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 77 279 (accept_3_4 61 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 77 279 (Polychromatic418967fa.accept_21_18_14_6_1_8278 60 77 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 77 279
  (Polychromatic418967fa.accept_13_7_12_6_1_1039 59 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 77 279 (accept_3_4 58 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  77 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 57 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 77 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 77 279 (accept_3_4 55 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 77 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 77 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 77 279
  (Polychromatic418967fa.accept_15_8_2_9_1_3200 53 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 77 279 (accept_3_4 52 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  77 279 (Polychromatic418967fa.accept_18_15_5_9_1_5529 51 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 77 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 50 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 77 279 (accept_3_4 49 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 77 279 (Polychromatic418967fa.accept_10_8_7_9_1_425 48 77 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 77 279
  (Polychromatic418967fa.accept_20_7_17_19_1_4229 47 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 77 279 (accept_3_4 46 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  77 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 45 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 77 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 77 279 (accept_3_4 43 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 77 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 77 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 77 279
  (Polychromatic418967fa.accept_13_2_12_6_1_2394 41 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 77 279 (accept_3_4 40 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  77 279 (Polychromatic418967fa.accept_17_5_9_7_1_6185 39 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 77 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 77 279 (accept_3_4 37 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 77 279 (Polychromatic418967fa.accept_13_10_12_6_1_991 36 77 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 77 279
  (Polychromatic418967fa.accept_19_16_1_13_1_4860 35 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 77 279 (accept_3_4 34 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  77 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 33 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 77 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 77 279 (accept_3_4 31 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 77 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 77 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 77 279
  (Polychromatic418967fa.accept_14_1_7_13_1_333 29 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 77 279 (accept_3_4 28 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  77 279 (Polychromatic418967fa.accept_19_8_1_13_1_10590 27 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 77 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 77 279 (accept_3_4 25 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 77 279 (Polychromatic418967fa.accept_21_3_14_6_1_11325 24 77 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 77 279
  (Polychromatic418967fa.accept_13_10_12_6_1_991 23 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 77 279 (accept_3_4 22 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  77 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 21 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 77 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 77 279 (accept_3_4 19 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 77 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 77 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 77 279
  (Polychromatic418967fa.accept_22_17_11_15_1_15688 17 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 77 279 (accept_3_4 16 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 77 279 (Polychromatic418967fa.accept_13_2_12_6_1_2394 15 77 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 77 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 77 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 77 279 (accept_3_4 13 77 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 77 279 (Polychromatic418967fa.accept_10_2_7_9_1_783
  12 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 77 279
  (Polychromatic418967fa.accept_15_11_2_9_1_1480 11 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 77 279 (accept_3_4 10 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  77 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 9 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 77 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 77 279 (accept_3_4 7 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 77 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 77 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 77 279
  (Polychromatic418967fa.accept_13_5_12_6_1_508 5 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 77 279 (accept_3_4 4 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 77
  279 (Polychromatic418967fa.accept_21_3_14_6_1_11325 3 77 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 77 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 77 279 (accept_3_4 1 77 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 77 279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 76 279 (allA_succ_of_accept 75 76 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 75 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 76 279 (accept_3_5 74 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 76 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 76 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 76 279
  (Polychromatic418967fa.accept_16_8_12_7_1_2399 72 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 76 279 (accept_3_5 71 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  76 279 (Polychromatic418967fa.accept_13_5_11_6_1_505 70 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 76 279 (Polychromatic418967fa.accept_13_4_11_6_1_1033 69 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 76 279 (accept_3_5 68 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 76 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 76 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 76 279
  (Polychromatic418967fa.accept_12_6_4_3_1_361 66 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 76 279 (accept_3_5 65 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  76 279 (Polychromatic418967fa.accept_24_16_4_15_1_17096 64 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 76 279 (Polychromatic418967fa.accept_10_3_6_9_1_779 63 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 76 279 (accept_3_5 62 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 76 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 76 279
  (Polychromatic418967fa.accept_11_5_10_4_1_1157 60 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 76 279 (accept_3_5 59 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  76 279 (Polychromatic418967fa.accept_21_16_13_6_1_17095 58 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 76 279 (Polychromatic418967fa.accept_13_5_11_6_1_505 57 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 76 279 (accept_3_5 56 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 76 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 76 279
  (Polychromatic418967fa.accept_12_6_4_3_1_361 54 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 76 279 (accept_3_5 53 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  76 279 (Polychromatic418967fa.accept_15_7_1_9_1_1500 52 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 76 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 51 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 76 279 (accept_3_5 50 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 76 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 76 279
  (Polychromatic418967fa.accept_17_14_8_7_1_6183 48 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 76 279 (accept_3_5 47 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  76 279 (Polychromatic418967fa.accept_21_4_13_6_1_6618 46 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 76 279 (Polychromatic418967fa.accept_10_5_6_9_1_2235 45 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 76 279 (accept_3_5 44 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 76 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 76 279
  (Polychromatic418967fa.accept_12_6_4_3_1_361 42 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 76 279 (accept_3_5 41 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  76 279 (Polychromatic418967fa.accept_14_12_6_13_1_3173 40 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 76 279 (Polychromatic418967fa.accept_21_18_13_6_1_12763 39 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 76 279 (accept_3_5 38 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 76 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 76 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 76 279
  (Polychromatic418967fa.accept_15_6_1_9_1_1476 36 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 76 279 (accept_3_5 35 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  76 279 (Polychromatic418967fa.accept_13_8_11_6_1_1035 34 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 76 279 (Polychromatic418967fa.accept_10_3_6_9_1_779 33 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 76 279 (accept_3_5 32 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 76 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 76 279
  (Polychromatic418967fa.accept_12_6_4_3_1_361 30 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 76 279 (accept_3_5 29 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  76 279 (Polychromatic418967fa.accept_21_7_13_6_1_349 28 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 76 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 27 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 76 279 (accept_3_5 26 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 76 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 76 279
  (Polychromatic418967fa.accept_16_8_12_7_1_2399 24 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 76 279 (accept_3_5 23 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  76 279 (Polychromatic418967fa.accept_15_7_1_9_1_1500 22 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 76 279 (Polychromatic418967fa.accept_13_8_11_6_1_1035 21 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 76 279 (accept_3_5 20 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 76 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 76 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 76 279
  (Polychromatic418967fa.accept_12_6_4_3_1_361 18 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 76 279 (accept_3_5 17 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  76 279 (Polychromatic418967fa.accept_11_5_10_4_1_1157 16 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 76 279 (Polychromatic418967fa.accept_10_5_6_9_1_2235 15 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 76 279 (accept_3_5 14 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 76 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 76 279
  (Polychromatic418967fa.accept_14_12_6_13_1_3173 12 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 76 279 (accept_3_5 11 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  76 279 (Polychromatic418967fa.accept_15_10_1_9_1_5356 10 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 76 279 (Polychromatic418967fa.accept_20_9_16_19_1_12984 9 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 76 279 (accept_3_5 8 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 76 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 76 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 76 279
  (Polychromatic418967fa.accept_12_6_4_3_1_361 6 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 76 279 (accept_3_5 5 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 76
  279 (Polychromatic418967fa.accept_13_4_11_6_1_1033 4 76 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 76 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 3 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 76 279 (accept_3_5 2 76 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 76 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 76 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 76
  279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 75 279 (allA_succ_of_accept
  74 75 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 74 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 75 279 (Polychromatic418967fa.accept_18_1_3_9_1_328 73 75 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 75 279 3 24 25 93 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 75 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 71 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 75 279 (Polychromatic418967fa.accept_13_5_10_6_1_2361 70 75 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 75 279 3 23 25 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 75 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 68
  75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 75 279
  (Polychromatic418967fa.accept_7_4_5_6_1_344 67 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 75 279 3 22 25 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 65 75 279 (Polychromatic418967fa.accept_19_8_18_13_1_11803 65 75 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 75 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 64 75 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 75 279 3 21 25 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 75 279
  (Polychromatic418967fa.accept_14_6_5_13_1_367 62 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 75 279 (Polychromatic418967fa.accept_10_1_5_9_1_157 61 75 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 75 279 3 20 25 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 75 279
  (Polychromatic418967fa.accept_21_17_12_6_1_12761 59 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 75 279 (Polychromatic418967fa.accept_19_1_18_13_1_7796 58 75 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 75 279 3 19 25 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 75 279
  (Polychromatic418967fa.accept_10_6_5_9_1_1233 56 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 75 279 (Polychromatic418967fa.accept_13_3_10_6_1_2382 55 75 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 75 279 3 18 25 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 75 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 53
  75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 75 279
  (Polychromatic418967fa.accept_8_4_3_7_1_491 52 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 75 279 3 17 25 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 75 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 50 75 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 75 279 (Polychromatic418967fa.accept_18_13_3_9_1_4233 49 75
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 75 279 3 16 25 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 75 279
  (Polychromatic418967fa.accept_16_15_11_7_1_6951 47 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 75 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 46 75 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 75 279 3 15 25 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 75 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 44
  75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 75 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 43 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 75 279 3 14 25 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 75 279 (Polychromatic418967fa.accept_10_1_5_9_1_157 41 75 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 75 279 (Polychromatic418967fa.accept_21_19_12_6_1_6689 40 75
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 75 279 3 13 25 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 75 279
  (Polychromatic418967fa.accept_13_12_10_6_1_3212 38 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 75 279 (Polychromatic418967fa.accept_16_5_11_7_1_5635 37 75 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 75 279 3 12 25 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 75 279 (Polychromatic418967fa.accept_11_2_9_4_1_310 35
  75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 75 279
  (Polychromatic418967fa.accept_10_4_5_9_1_1231 34 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 75 279 3 11 25 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 75 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 32 75 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 75 279 (Polychromatic418967fa.accept_10_1_5_9_1_157 31 75 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 75 279 3 10 25 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 75 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 29 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 75 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 28 75 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 75 279 3 9 25 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 75 279 (Polychromatic418967fa.accept_10_6_5_9_1_1233 26 75 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 75 279
  (Polychromatic418967fa.accept_7_4_5_6_1_344 25 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 75 279 3 8 25 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 75 279 (Polychromatic418967fa.accept_21_2_12_6_1_6658 23 75 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 75 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 22 75 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 75 279 3 7 25 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 75 279
  (Polychromatic418967fa.accept_8_4_3_7_1_491 20 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 75 279 (Polychromatic418967fa.accept_16_3_11_7_1_770 19 75 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 75 279 3 6 25 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 75 279 (Polychromatic418967fa.accept_13_4_10_6_1_989 17 75 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 75 279
  (Polychromatic418967fa.accept_10_6_5_9_1_1233 16 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 75 279 3 5 25 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 75 279 (Polychromatic418967fa.accept_10_4_5_9_1_1231 14 75 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 75 279 (Polychromatic418967fa.accept_11_2_9_4_1_310 13 75 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 75 279 3 4 25 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 75 279
  (Polychromatic418967fa.accept_7_4_5_6_1_344 11 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 75 279 (Polychromatic418967fa.accept_20_10_15_19_1_12983 10 75 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 75 279 3 3 25 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 75 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 8 75
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 75 279
  (Polychromatic418967fa.accept_18_7_3_9_1_1020 7 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 75 279 3 2 25 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 75 279 (Polychromatic418967fa.accept_13_5_10_6_1_2361 5 75 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 75 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 4 75 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 75 279 3 1 25 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 75 279
  (Polychromatic418967fa.accept_11_2_9_4_1_310 2 75 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 75 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 1 75 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 75
  279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 74 279 (allA_succ_of_accept
  73 74 279 (accept_3_4 73 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 74 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 72 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 74 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 74 279 (accept_3_4 70 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 74 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 74 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 74 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 68
  74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 74 279 (accept_3_4 67 74
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 74 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 66 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 74 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 65 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 74 279 (accept_3_4 64 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 74 279 (Polychromatic418967fa.accept_10_3_4_9_1_15 63 74 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 74 279 (Polychromatic418967fa.accept_11_7_8_4_1_718
  62 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 74 279 (accept_3_4 61
  74 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 74 279
  (Polychromatic418967fa.accept_18_6_2_9_1_3056 60 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 74 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 74 279 (accept_3_4 58 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 74 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 74 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 74 279 (Polychromatic418967fa.accept_11_1_8_4_1_717
  56 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 74 279 (accept_3_4 55
  74 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 74 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 54 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 74 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 74 279 (accept_3_4 52 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 74 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 51 74 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 74 279 (Polychromatic418967fa.accept_15_5_14_9_1_274
  50 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 74 279 (accept_3_4 49
  74 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 74 279
  (Polychromatic418967fa.accept_10_8_4_9_1_1229 48 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 74 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 74 279 (accept_3_4 46 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 74 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 74 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 74 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 44
  74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 74 279 (accept_3_4 43 74
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 74 279
  (Polychromatic418967fa.accept_12_6_2_3_1_354 42 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 74 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 74 279 (accept_3_4 40 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 74 279 (Polychromatic418967fa.accept_18_3_2_9_1_1013 39 74 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 74 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 38
  74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 74 279 (accept_3_4 37 74
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 74 279
  (Polychromatic418967fa.accept_13_10_9_6_1_1026 36 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 74 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 74 279 (accept_3_4 34 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 74 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 74 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 74 279 (Polychromatic418967fa.accept_24_8_2_15_1_6933
  32 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 74 279 (accept_3_4 31
  74 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 74 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 30 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 74 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 74 279 (accept_3_4 28 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 74 279 (Polychromatic418967fa.accept_13_1_9_6_1_146 27 74 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 74 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 26
  74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 74 279 (accept_3_4 25 74
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 74 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 24 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 74 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 74 279 (accept_3_4 22 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 74 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 74 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 74 279 (Polychromatic418967fa.accept_13_7_9_6_1_148
  20 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 74 279 (accept_3_4 19
  74 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 74 279
  (Polychromatic418967fa.accept_10_8_4_9_1_1229 18 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 74 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 74 279 (accept_3_4 16 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 74 279 (Polychromatic418967fa.accept_10_5_4_9_1_420 15 74 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 74 279 (Polychromatic418967fa.accept_13_1_9_6_1_146
  14 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 74 279 (accept_3_4 13
  74 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 74 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 12 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 74 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 74 279 (accept_3_4 10 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 74 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 74 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 74 279 (Polychromatic418967fa.accept_10_8_4_9_1_1229 8
  74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 74 279 (accept_3_4 7 74 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 74 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 6
  74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 74 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 5 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 74 279 (accept_3_4 4 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 74
  279 (Polychromatic418967fa.accept_7_3_4_6_1_329 3 74 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 74 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 2 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 74 279 (accept_3_4 1 74 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 74 279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 73
  279 (allA_succ_of_accept 72 73 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 72 73 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 73 279 (accept_3_5 71 73 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 73 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 73 279 (Polychromatic418967fa.accept_11_3_7_4_1_1133
  69 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 73 279 (accept_3_5 68
  73 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 73 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 67 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 73 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 73 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 73 279 (accept_3_5 65 73 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 73 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 73 279 (Polychromatic418967fa.accept_11_8_7_4_1_3011
  63 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 73 279 (accept_3_5 62
  73 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 73 279
  (Polychromatic418967fa.accept_16_13_9_7_1_4532 61 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 73 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 60 73 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 73 279 (accept_3_5 59 73 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 73 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 73 279 (Polychromatic418967fa.accept_12_9_1_3_1_350
  57 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 73 279 (accept_3_5 56
  73 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 73 279
  (Polychromatic418967fa.accept_19_17_16_13_1_4900 55 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 73 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 73 279 (accept_3_5 53 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 73 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 73 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 73 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 51 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 73 279 (accept_3_5 50 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  73 279 (Polychromatic418967fa.accept_15_4_13_9_1_3197 49 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 73 279 (Polychromatic418967fa.accept_15_3_13_9_1_3196 48 73 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 73 279 (accept_3_5 47 73 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 73 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 73 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 73 279
  (Polychromatic418967fa.accept_12_9_1_3_1_350 45 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 73 279 (accept_3_5 44 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  73 279 (Polychromatic418967fa.accept_17_9_5_7_1_3802 43 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 73 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 73 279 (accept_3_5 41 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 73 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 73 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 73 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 39 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 73 279 (accept_3_5 38 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  73 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 37 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 73 279 (Polychromatic418967fa.accept_10_6_3_9_1_1207 36 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 73 279 (accept_3_5 35 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 73 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 73 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 73 279
  (Polychromatic418967fa.accept_12_9_1_3_1_350 33 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 73 279 (accept_3_5 32 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  73 279 (Polychromatic418967fa.accept_19_12_16_13_1_9123 31 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 73 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 73 279 (accept_3_5 29 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 73 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 73 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 73 279
  (Polychromatic418967fa.accept_13_1_8_6_1_1016 27 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 73 279 (accept_3_5 26 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  73 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 25 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 73 279 (Polychromatic418967fa.accept_10_4_3_9_1_1262 24 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 73 279 (accept_3_5 23 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 73 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 73 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 73 279
  (Polychromatic418967fa.accept_12_9_1_3_1_350 21 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 73 279 (accept_3_5 20 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  73 279 (Polychromatic418967fa.accept_11_8_7_4_1_3011 19 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 73 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 73 279 (accept_3_5 17 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 73 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 73 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 73 279
  (Polychromatic418967fa.accept_13_2_8_6_1_2390 15 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 73 279 (accept_3_5 14 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  73 279 (Polychromatic418967fa.accept_16_13_9_7_1_4532 13 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 73 279 (Polychromatic418967fa.accept_17_12_5_7_1_6179 12 73 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 73 279 (accept_3_5 11 73 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 73 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 73 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 73 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 9 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 73 279 (accept_3_5 8 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 73
  279 (Polychromatic418967fa.accept_15_7_13_9_1_1466 7 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 73 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 73 279 (accept_3_5 5 73 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 73 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 73 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 73 279
  (Polychromatic418967fa.accept_11_3_7_4_1_1133 3 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 73 279 (accept_3_5 2 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 73
  279 (Polychromatic418967fa.accept_13_1_8_6_1_1016 1 73 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 73 279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 72
  279 (allA_succ_of_accept 71 72 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 71 72 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 72 279 (Polychromatic418967fa.accept_15_10_12_9_1_776 70 72
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 72 279 3 23 24 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 72 279
  (Polychromatic418967fa.accept_11_2_6_4_1_3028 68 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 72 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 67 72 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 72 279 3 22 24 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 72 279 (Polychromatic418967fa.accept_15_5_12_9_1_2253
  65 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 72 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 64 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 72 279 9 7 8 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 72 279 (Polychromatic418967fa.accept_20_2_12_19_1_11651 62 72 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 72 279 (Polychromatic418967fa.accept_10_1_2_9_1_152 61 72 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 72 279 3 20 24 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 72 279
  (Polychromatic418967fa.accept_7_3_2_6_1_56 59 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 72 279 (Polychromatic418967fa.accept_21_16_9_6_1_8335 58 72 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 72 279 3 19 24 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 72 279 (Polychromatic418967fa.accept_13_4_7_6_1_2359
  56 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 72 279
  (Polychromatic418967fa.accept_15_10_12_9_1_776 55 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 72 279 9 6 8 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 72 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 53 72 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 72 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 52 72 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 72 279 3 17 24 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 72 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 50 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 72 279 (Polychromatic418967fa.accept_15_4_12_9_1_773 49 72 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 72 279 3 16 24 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 72 279 (Polychromatic418967fa.accept_10_7_2_9_1_775 47
  72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 72 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 46 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 72 279 9 5 8 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 72 279 (Polychromatic418967fa.accept_15_14_12_9_1_3216 44 72 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 72 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 43 72 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 72 279 3 14 24 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 72 279
  (Polychromatic418967fa.accept_10_1_2_9_1_152 41 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 72 279 (Polychromatic418967fa.accept_13_1_7_6_1_142 40 72 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 72 279 3 13 24 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 72 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 38
  72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 72 279
  (Polychromatic418967fa.accept_10_7_2_9_1_775 37 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 72 279 9 4 8 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 72 279 (Polychromatic418967fa.accept_11_2_6_4_1_3028 35 72 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 72 279 (Polychromatic418967fa.accept_15_4_12_9_1_773 34 72 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 72 279 3 11 24 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 72 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 32 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 72 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 31 72 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 72 279 3 10 24 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 72 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 29
  72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 72 279
  (Polychromatic418967fa.accept_16_12_8_7_1_4530 28 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 72 279 9 3 8 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 72 279 (Polychromatic418967fa.accept_19_7_15_13_1_9152 26 72 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 72 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 25 72 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 72 279 3 8 24 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 72 279
  (Polychromatic418967fa.accept_19_4_15_13_1_13215 23 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 72 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 22 72 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 72 279 3 7 24 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 72 279 (Polychromatic418967fa.accept_15_5_12_9_1_2253
  20 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 72 279
  (Polychromatic418967fa.accept_15_4_12_9_1_773 19 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 72 279 9 2 8 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 72 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 17 72 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 72 279 (Polychromatic418967fa.accept_19_16_15_13_1_1335 16 72
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 72 279 3 5 24 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 72 279
  (Polychromatic418967fa.accept_13_1_7_6_1_142 14 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 72 279 (Polychromatic418967fa.accept_11_2_6_4_1_3028 13 72 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 72 279 3 4 24 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 72 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 11 72 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 72 279
  (Polychromatic418967fa.accept_7_3_2_6_1_56 10 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 72 279 9 1 8 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 72 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 8 72 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 72 279 (Polychromatic418967fa.accept_10_7_2_9_1_775 7 72 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 72 279 3 2 24 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 72 279
  (Polychromatic418967fa.accept_15_5_12_9_1_2253 5 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 72 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 4 72 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 72 279 3 1 24 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 72 279 (Polychromatic418967fa.accept_11_2_6_4_1_3028 2 72 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 72 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 1 72 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 72 279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 71 279
  (allA_succ_of_accept 70 71 279 (accept_3_4 70 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69
  71 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 69 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 71 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 71 279 (accept_3_4 67 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 71 279 (Polychromatic418967fa.accept_15_6_11_9_1_3215 66 71 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 71 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 65 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 71 279 (accept_3_4 64 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63
  71 279 (Polychromatic418967fa.accept_14_7_1_13_1_357 63 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 71 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 62 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 71 279 (accept_3_4 61 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 71 279 (Polychromatic418967fa.accept_23_14_2_3_1_17094 60 71 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 71 279
  (Polychromatic418967fa.accept_23_13_2_3_1_12451 59 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 71 279 (accept_3_4 58 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  71 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 57 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 71 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 71 279 (accept_3_4 55 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 71 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 54 71 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 71 279
  (Polychromatic418967fa.accept_19_15_14_13_1_2343 53 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 71 279 (accept_3_4 52 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 71 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 51 71 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 71 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 50 71 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 71 279 (accept_3_4 49 71 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 71 279 (Polychromatic418967fa.accept_10_8_1_9_1_413
  48 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 71 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 47 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 71 279 (accept_3_4 46 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  71 279 (Polychromatic418967fa.accept_10_5_1_9_1_791 45 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 71 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 71 279 (accept_3_4 43 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 71 279 (Polychromatic418967fa.accept_10_2_1_9_1_1248 42 71 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 71 279
  (Polychromatic418967fa.accept_35_6_1_34_1_17093 41 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 71 279 (accept_3_4 40 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  71 279 (Polychromatic418967fa.accept_19_1_14_13_1_6294 39 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 71 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 38 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 71 279 (accept_3_4 37 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 71 279 (Polychromatic418967fa.accept_15_6_11_9_1_3215 36 71 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 71 279
  (Polychromatic418967fa.accept_10_5_1_9_1_791 35 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 71 279 (accept_3_4 34 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  71 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 33 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 71 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 71 279 (accept_3_4 31 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 71 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 30 71 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 71 279
  (Polychromatic418967fa.accept_17_12_3_7_1_7410 29 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 71 279 (accept_3_4 28 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  71 279 (Polychromatic418967fa.accept_17_10_3_7_1_1679 27 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 71 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 71 279 (accept_3_4 25 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 71 279 (Polychromatic418967fa.accept_19_5_14_13_1_7816 24 71 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 71 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 23 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 71 279 (accept_3_4 22 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  71 279 (Polychromatic418967fa.accept_11_10_5_4_1_711 21 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 71 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 71 279 (accept_3_4 19 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 71 279 (Polychromatic418967fa.accept_10_8_1_9_1_413 18 71 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 71 279
  (Polychromatic418967fa.accept_15_2_11_9_1_263 17 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 71 279 (accept_3_4 16 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  71 279 (Polychromatic418967fa.accept_10_5_1_9_1_791 15 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 71 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 71 279 (accept_3_4 13 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 71 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 12 71 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 71 279
  (Polychromatic418967fa.accept_22_11_5_15_1_7826 11 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 71 279 (accept_3_4 10 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  71 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 9 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 71 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 71 279 (accept_3_4 7 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 71 279 (Polychromatic418967fa.accept_15_6_11_9_1_3215 6 71 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 71 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 5 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 71 279 (accept_3_4 4 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 71
  279 (Polychromatic418967fa.accept_21_3_8_6_1_11345 3 71 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 71 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 71 279 (accept_3_4 1 71 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 71 279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 70 279 (allA_succ_of_accept 69 70 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 70 279 (accept_3_5 68 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 70 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 70 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 70 279
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 66 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 70 279 (accept_3_5 65 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  70 279 (Polychromatic418967fa.accept_13_12_5_6_1_1050 64 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 70 279 (Polychromatic418967fa.accept_13_11_5_6_1_519 63 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 70 279 (accept_3_5 62 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 70 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 70 279
  (Polychromatic418967fa.accept_17_9_2_7_1_2689 60 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 70 279 (accept_3_5 59 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  70 279 (Polychromatic418967fa.accept_21_16_7_6_1_6687 58 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 70 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 70 279 (accept_3_5 56 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 70 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 70 279
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 54 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 70 279 (accept_3_5 53 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  70 279 (Polychromatic418967fa.accept_22_8_4_15_1_11078 52 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 70 279 (Polychromatic418967fa.accept_13_12_5_6_1_1050 51 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 70 279 (accept_3_5 50 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 70 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 70 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 70 279
  (Polychromatic418967fa.accept_15_3_10_9_1_769 48 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 70 279 (accept_3_5 47 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  70 279 (Polychromatic418967fa.accept_15_1_10_9_1_1495 46 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 70 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 70 279 (accept_3_5 44 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 70 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 70 279
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 42 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 70 279 (accept_3_5 41 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  70 279 (Polychromatic418967fa.accept_13_1_5_6_1_1048 40 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 70 279 (Polychromatic418967fa.accept_21_18_7_6_1_3609 39 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 70 279 (accept_3_5 38 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 70 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 70 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 70 279
  (Polychromatic418967fa.accept_13_10_5_6_1_1671 36 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 70 279 (accept_3_5 35 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  70 279 (Polychromatic418967fa.accept_15_4_10_9_1_4298 34 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 70 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 70 279 (accept_3_5 32 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 70 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 70 279
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 30 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 70 279 (accept_3_5 29 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  70 279 (Polychromatic418967fa.accept_27_1_16_9_1_17092 28 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 70 279 (Polychromatic418967fa.accept_13_1_5_6_1_1048 27 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 70 279 (accept_3_5 26 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 70 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 70 279
  (Polychromatic418967fa.accept_13_11_5_6_1_519 24 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 70 279 (accept_3_5 23 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  70 279 (Polychromatic418967fa.accept_21_1_7_6_1_8219 22 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 70 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 70 279 (accept_3_5 20 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 70 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 70 279
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 18 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 70 279 (accept_3_5 17 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  70 279 (Polychromatic418967fa.accept_13_3_5_6_1_3192 16 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 70 279 (Polychromatic418967fa.accept_16_15_6_7_1_4512 15 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 70 279 (accept_3_5 14 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 70 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 70 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 70 279
  (Polychromatic418967fa.accept_13_12_5_6_1_1050 12 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 70 279 (accept_3_5 11 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  70 279 (Polychromatic418967fa.accept_13_10_5_6_1_1671 10 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 70 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 70 279 (accept_3_5 8 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 70 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 70 279
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 6 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 70 279 (accept_3_5 5 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 70
  279 (Polychromatic418967fa.accept_13_4_5_6_1_3201 4 70 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 70 279 (Polychromatic418967fa.accept_13_3_5_6_1_3192 3 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 70 279 (accept_3_5 2 70 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 70 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 70 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 70
  279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 69 279 (allA_succ_of_accept 68 69
  279 (Polychromatic418967fa.accept_19_11_12_13_1_4844 68 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 69 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 67 69 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 69 279 3 22 23 93 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 69 279
  (Polychromatic418967fa.accept_12_5_9_3_1_85 65 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 69 279 (Polychromatic418967fa.accept_18_10_15_9_1_1054 64 69 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 69 279 3 21 23 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 69 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 62
  69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 69 279
  (Polychromatic418967fa.accept_12_1_9_3_1_370 61 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 69 279 3 20 23 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 69 279 (Polychromatic418967fa.accept_12_11_9_3_1_792 59 69 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 69 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 69 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 69 279 3 19 23 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 69 279
  (Polychromatic418967fa.accept_19_18_12_13_1_2311 56 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 69 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 55 69 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 69 279 3 18 23 93 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 69 279
  (Polychromatic418967fa.accept_12_5_9_3_1_85 53 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 69 279 (Polychromatic418967fa.accept_18_16_15_9_1_6852 52 69 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 69 279 3 17 23 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 69 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 50
  69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 69 279
  (Polychromatic418967fa.accept_12_1_9_3_1_370 49 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 69 279 3 16 23 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 69 279 (Polychromatic418967fa.accept_12_11_9_3_1_792 47 69 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 69 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 69 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 69 279 3 15 23 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 69 279
  (Polychromatic418967fa.accept_13_5_4_6_1_2371 44 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 69 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 43 69 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 69 279 3 14 23 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 69 279 (Polychromatic418967fa.accept_12_5_9_3_1_85 41
  69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 69 279
  (Polychromatic418967fa.accept_11_7_3_4_1_729 40 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 69 279 3 13 23 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 69 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 69 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 69 279 (Polychromatic418967fa.accept_12_1_9_3_1_370 37 69 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 69 279 3 12 23 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 69 279
  (Polychromatic418967fa.accept_12_11_9_3_1_792 35 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 69 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 69 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 69 279 3 11 23 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 69 279
  (Polychromatic418967fa.accept_20_12_9_19_1_10097 32 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 69 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 31 69 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 69 279 3 10 23 93 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 69 279
  (Polychromatic418967fa.accept_11_7_3_4_1_729 29 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 69 279 (Polychromatic418967fa.accept_13_2_4_6_1_2356 28 69 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 69 279 3 9 23 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 69 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 69 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 69 279
  (Polychromatic418967fa.accept_12_1_9_3_1_370 25 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 69 279 3 8 23 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 69 279 (Polychromatic418967fa.accept_12_11_9_3_1_792 23 69 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 69 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 69 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 69 279 3 7 23 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 69 279
  (Polychromatic418967fa.accept_13_7_4_6_1_3221 20 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 69 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 19 69 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 69 279 3 6 23 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 69 279 (Polychromatic418967fa.accept_12_5_9_3_1_85 17 69 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 69 279
  (Polychromatic418967fa.accept_18_16_15_9_1_6852 16 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 69 279 3 5 23 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 69 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 69 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 69 279 (Polychromatic418967fa.accept_12_1_9_3_1_370 13 69 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 69 279 3 4 23 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 69 279
  (Polychromatic418967fa.accept_12_11_9_3_1_792 11 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 69 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 69 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 69 279 3 3 23 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 69 279 (Polychromatic418967fa.accept_17_8_1_7_1_7488 8 69 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 69 279
  (Polychromatic418967fa.accept_11_7_3_4_1_729 7 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 69 279 3 2 23 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 69 279 (Polychromatic418967fa.accept_12_5_9_3_1_85 5 69 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 69 279 (Polychromatic418967fa.accept_18_4_15_9_1_6882 4 69 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 69 279 3 1 23 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 69 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 2 69 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 69 279 (Polychromatic418967fa.accept_12_1_9_3_1_370 1 69 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 69 279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 68 279 (allA_succ_of_accept 67 68 279 (accept_3_4 67 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 68 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 66 68 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 68 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 65 68 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 68 279 (accept_3_4 64 68 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 68 279 (Polychromatic418967fa.accept_15_3_8_9_1_795
  63 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 68 279
  (Polychromatic418967fa.accept_13_10_3_6_1_1003 62 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 68 279 (accept_3_4 61 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60
  68 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 60 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 68 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 68 279 (accept_3_4 58 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 68 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 57 68 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 68 279
  (Polychromatic418967fa.accept_16_8_4_7_1_3390 56 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 68 279 (accept_3_4 55 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  68 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 54 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 68 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 68 279 (accept_3_4 52 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 68 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 51 68 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 68 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 50 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 68 279 (accept_3_4 49 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  68 279 (Polychromatic418967fa.accept_13_9_3_6_1_1661 48 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 68 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 68 279 (accept_3_4 46 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 68 279 (Polychromatic418967fa.accept_16_13_4_7_1_1537 45 68 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 68 279
  (Polychromatic418967fa.accept_10_4_8_9_1_784 44 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 68 279 (accept_3_4 43 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  68 279 (Polychromatic418967fa.accept_11_9_2_4_1_707 42 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 68 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 68 279 (accept_3_4 40 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 68 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 39 68 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 68 279
  (Polychromatic418967fa.accept_27_11_14_9_1_5575 38 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 68 279 (accept_3_4 37 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  68 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 36 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 68 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 68 279 (accept_3_4 34 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 68 279 (Polychromatic418967fa.accept_15_3_8_9_1_795 33 68 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 68 279
  (Polychromatic418967fa.accept_7_4_5_6_1_344 32 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 68 279 (accept_3_4 31 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  68 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 30 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 68 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 68 279 (accept_3_4 28 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 68 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 27 68 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 68 279
  (Polychromatic418967fa.accept_19_7_11_13_1_11853 26 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 68 279 (accept_3_4 25 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 68 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 24 68 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 68 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 68 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 68 279 (accept_3_4 22 68 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 68 279 (Polychromatic418967fa.accept_10_1_8_9_1_787
  21 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 68 279
  (Polychromatic418967fa.accept_11_9_2_4_1_707 20 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 68 279 (accept_3_4 19 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  68 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 18 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 68 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 68 279 (accept_3_4 16 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 68 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 15 68 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 68 279
  (Polychromatic418967fa.accept_10_4_8_9_1_784 14 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 68 279 (accept_3_4 13 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  68 279 (Polychromatic418967fa.accept_16_12_4_7_1_3391 12 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 68 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 68 279 (accept_3_4 10 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 68 279 (Polychromatic418967fa.accept_11_9_2_4_1_707 9 68 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 68 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 8 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 68 279 (accept_3_4 7 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 68
  279 (Polychromatic418967fa.accept_11_6_2_4_1_1703 6 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 68 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 68 279 (accept_3_4 4 68 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 68 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 3 68 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 68 279
  (Polychromatic418967fa.accept_15_2_8_9_1_4294 2 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 68 279 (accept_3_4 1 68 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 68
  279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 67 279 (allA_succ_of_accept 66 67
  279 (Polychromatic418967fa.accept_7_3_4_6_1_329 66 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 67 279 (accept_3_5 65 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  67 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 67 279 (Polychromatic418967fa.accept_11_8_1_4_1_2318 63 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 67 279 (accept_3_5 62 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 67 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 61 67 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 67 279
  (Polychromatic418967fa.accept_8_4_3_7_1_491 60 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 67 279 (accept_3_5 59 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  67 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 58 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 67 279 (Polychromatic418967fa.accept_12_9_7_3_1_1309 57 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 67 279 (accept_3_5 56 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 67 279 (Polychromatic418967fa.accept_21_13_4_6_1_6668 55 67 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 67 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 54 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 67 279 (accept_3_5 53 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  67 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 67 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 51 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 67 279 (accept_3_5 50 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 67 279 (Polychromatic418967fa.accept_13_10_2_6_1_1044 49 67 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 67 279
  (Polychromatic418967fa.accept_10_8_7_9_1_425 48 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 67 279 (accept_3_5 47 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  67 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 67 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 45 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 67 279 (accept_3_5 44 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 67 279 (Polychromatic418967fa.accept_13_4_2_6_1_1043 43 67 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 67 279
  (Polychromatic418967fa.accept_10_2_7_9_1_783 42 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 67 279 (accept_3_5 41 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  67 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 67 279 (Polychromatic418967fa.accept_18_3_13_9_1_4260 39 67 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 67 279 (accept_3_5 38 67 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 67 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 37 67 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 67 279
  (Polychromatic418967fa.accept_8_4_3_7_1_491 36 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 67 279 (accept_3_5 35 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  67 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 67 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 33 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 67 279 (accept_3_5 32 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 67 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 31 67 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 67 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 30 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 67 279 (accept_3_5 29 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  67 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 67 279 (Polychromatic418967fa.accept_13_1_2_6_1_515 27 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 67 279 (accept_3_5 26 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 67 279 (Polychromatic418967fa.accept_13_12_2_6_1_2396 25 67 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 67 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 24 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 67 279 (accept_3_5 23 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  67 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 67 279 (Polychromatic418967fa.accept_12_9_7_3_1_1309 21 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 67 279 (accept_3_5 20 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 67 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 19 67 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 67 279
  (Polychromatic418967fa.accept_10_8_7_9_1_425 18 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 67 279 (accept_3_5 17 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  67 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 67 279 (Polychromatic418967fa.accept_16_15_3_7_1_3389 15 67 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 67 279 (accept_3_5 14 67 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 67 279 (Polychromatic418967fa.accept_15_13_7_9_1_3210 13 67
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 67 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 12 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 67 279 (accept_3_5 11 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  67 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 67 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 9 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 67 279 (accept_3_5 8 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 67 279 (Polychromatic418967fa.accept_21_7_4_6_1_11287 7 67 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 67 279
  (Polychromatic418967fa.accept_17_6_16_7_1_12533 6 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 67 279 (accept_3_5 5 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 67
  279 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 67 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 67 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 3 67 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 67 279 (accept_3_5 2 67 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 67 279 (Polychromatic418967fa.accept_13_1_2_6_1_515 1 67 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 67
  279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 66 279 (allA_succ_of_accept 65 66
  279 (Polychromatic418967fa.accept_4_1_2_3_1_9 65 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 66 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 64 66 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 66 279 3 21 22 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 66 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 62
  66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 66 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 61 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 66 279 3 20 22 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 66 279 (Polychromatic418967fa.accept_13_7_1_6_1_3287 59 66 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 66 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 58 66 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 66 279 3 19 22 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 66 279
  (Polychromatic418967fa.accept_12_8_6_3_1_366 56 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 66 279 (Polychromatic418967fa.accept_10_5_6_9_1_2235 55 66 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 66 279 3 18 22 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 66 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 66
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 66 279
  (Polychromatic418967fa.accept_12_4_6_3_1_332 52 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 66 279 3 17 22 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 66 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 50 66 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 66 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 66 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 66 279 3 16 22 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 66 279
  (Polychromatic418967fa.accept_13_8_1_6_1_997 47 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 66 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 46 66 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 66 279 3 15 22 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 66 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 44 66
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 66 279
  (Polychromatic418967fa.accept_10_3_6_9_1_779 43 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 66 279 3 14 22 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 66 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 66 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 66 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 40 66 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 66 279 3 13 22 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 66 279
  (Polychromatic418967fa.accept_12_2_6_3_1_331 38 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 66 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 66 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 66 279 3 12 22 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 66 279 (Polychromatic418967fa.accept_10_5_6_9_1_2235
  35 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 66 279
  (Polychromatic418967fa.accept_12_10_6_3_1_786 34 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 66 279 3 11 22 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 66 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 32 66 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 66 279 (Polychromatic418967fa.accept_13_5_1_6_1_2367 31 66 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 66 279 3 10 22 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 66 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 29 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 66 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 28 66 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 66 279 3 9 22 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 66 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 26 66 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 66 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 25 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 66 279 3 8 22 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 66 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 23 66 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 66 279 (Polychromatic418967fa.accept_12_10_6_3_1_786 22 66 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 66 279 3 7 22 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 66 279
  (Polychromatic418967fa.accept_12_8_6_3_1_366 20 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 66 279 (Polychromatic418967fa.accept_15_4_6_9_1_2269 19 66 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 66 279 3 6 22 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 66 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 66 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 66 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 16 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 66 279 3 5 22 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 66 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 14 66 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 66 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 66 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 66 279 3 4 22 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 66 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 11 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 66 279 (Polychromatic418967fa.accept_12_10_6_3_1_786 10 66 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 66 279 3 3 22 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 66 279 (Polychromatic418967fa.accept_12_8_6_3_1_366 8 66 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 66 279
  (Polychromatic418967fa.accept_13_7_1_6_1_3287 7 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 66 279 3 2 22 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 66 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 66 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 66 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 4 66 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 66 279 3 1 22 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 66 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 2 66 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 66 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 66 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 66 279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 65 279 (allA_succ_of_accept 64 65 279 (accept_3_4 64 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 65 279 (Polychromatic418967fa.accept_15_3_5_9_1_764 63 65 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 65 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 62 65 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 65 279 (accept_3_4 61 65 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 65 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 60
  65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 65 279
  (Polychromatic418967fa.accept_7_3_2_6_1_56 59 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 65 279 (accept_3_4 58 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  65 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 57 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 65 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 65 279 (accept_3_4 55 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 65 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 65 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 65 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 53 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 65 279 (accept_3_4 52 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  65 279 (Polychromatic418967fa.accept_10_1_5_9_1_157 51 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 65 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 50 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 65 279 (accept_3_4 49 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 65 279 (Polychromatic418967fa.accept_15_3_5_9_1_764 48 65 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 65 279
  (Polychromatic418967fa.accept_26_21_13_19_1_11757 47 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 65 279 (accept_3_4 46 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 65 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 45 65 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 65 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 65 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 65 279 (accept_3_4 43 65 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 65 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 42
  65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 65 279
  (Polychromatic418967fa.accept_10_1_5_9_1_157 41 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 65 279 (accept_3_4 40 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  65 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 39 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 65 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 65 279 (accept_3_4 37 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 65 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 36 65 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 65 279
  (Polychromatic418967fa.accept_20_15_5_19_1_5686 35 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 65 279 (accept_3_4 34 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  65 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 33 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 65 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 65 279 (accept_3_4 31 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 65 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 65 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 65 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 29 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 65 279 (accept_3_4 28 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  65 279 (Polychromatic418967fa.accept_11_5_10_4_1_1157 27 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 65 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 65 279 (accept_3_4 25 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 65 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 24 65 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 65 279
  (Polychromatic418967fa.accept_17_6_14_7_1_6115 23 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 65 279 (accept_3_4 22 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  65 279 (Polychromatic418967fa.accept_10_1_5_9_1_157 21 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 65 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 65 279 (accept_3_4 19 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 65 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 65 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 65 279
  (Polychromatic418967fa.accept_7_3_2_6_1_56 17 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 65 279 (accept_3_4 16 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  65 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 15 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 65 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 65 279 (accept_3_4 13 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 65 279 (Polychromatic418967fa.accept_15_12_5_9_1_3234 12 65 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 65 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 11 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 65 279 (accept_3_4 10 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  65 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 9 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 65 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 65 279 (accept_3_4 7 65 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 65 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 65 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 65 279
  (Polychromatic418967fa.accept_11_5_10_4_1_1157 5 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 65 279 (accept_3_4 4 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 65
  279 (Polychromatic418967fa.accept_7_3_2_6_1_56 3 65 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 65 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 65 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 65 279 (accept_3_4 1 65 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 65 279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 64 279
  (allA_succ_of_accept 63 64 279 (Polychromatic418967fa.accept_10_3_4_9_1_15 63 64 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 64 279 (accept_3_5 62 64 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 64 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 64 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 64 279 (Polychromatic418967fa.accept_19_3_7_13_1_2338
  60 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 64 279 (accept_3_5 59
  64 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 64 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 58 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 64 279 (Polychromatic418967fa.accept_11_2_9_4_1_310 57 64 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 64 279 (accept_3_5 56 64 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 64 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 64 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 64 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 54
  64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 64 279 (accept_3_5 53 64
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 64 279
  (Polychromatic418967fa.accept_23_6_18_3_1_12410 52 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 64 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 51 64 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 64 279 (accept_3_5 50 64 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 64 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 64 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 64 279 (Polychromatic418967fa.accept_10_8_4_9_1_1229
  48 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 64 279 (accept_3_5 47
  64 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 64 279
  (Polychromatic418967fa.accept_11_2_9_4_1_310 46 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 64 279 (Polychromatic418967fa.accept_10_5_4_9_1_420 45 64 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 64 279 (accept_3_5 44 64 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 64 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 64 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 64 279 (Polychromatic418967fa.accept_12_6_4_3_1_361
  42 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 64 279 (accept_3_5 41
  64 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 64 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 40 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 64 279 (Polychromatic418967fa.accept_19_1_7_13_1_4813 39 64 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 64 279 (accept_3_5 38 64 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 64 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 64 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 64 279 (Polychromatic418967fa.accept_13_10_12_6_1_991
  36 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 64 279 (accept_3_5 35
  64 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 64 279
  (Polychromatic418967fa.accept_19_15_7_13_1_11844 34 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 64 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 33 64 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 64 279 (accept_3_5 32 64 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 64 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 64 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 64 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 30 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 64 279 (accept_3_5 29 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  64 279 (Polychromatic418967fa.accept_10_8_4_9_1_1229 28 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 64 279 (Polychromatic418967fa.accept_15_12_4_9_1_3204 27 64 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 64 279 (accept_3_5 26 64 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 64 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 64 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 64 279
  (Polychromatic418967fa.accept_11_2_9_4_1_310 24 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 64 279 (accept_3_5 23 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  64 279 (Polychromatic418967fa.accept_19_3_7_13_1_2338 22 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 64 279 (Polychromatic418967fa.accept_14_7_8_13_1_3161 21 64 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 64 279 (accept_3_5 20 64 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 64 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 64 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 64 279
  (Polychromatic418967fa.accept_10_8_4_9_1_1229 18 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 64 279 (accept_3_5 17 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  64 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 16 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 64 279 (Polychromatic418967fa.accept_10_5_4_9_1_420 15 64 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 64 279 (accept_3_5 14 64 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 64 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 64 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 64 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 12 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 64 279 (accept_3_5 11 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  64 279 (Polychromatic418967fa.accept_13_10_12_6_1_991 10 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 64 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 9 64 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 64 279 (accept_3_5 8 64 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 64 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 64 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 64 279
  (Polychromatic418967fa.accept_12_6_4_3_1_361 6 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 64 279 (accept_3_5 5 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 64
  279 (Polychromatic418967fa.accept_19_4_7_13_1_3480 4 64 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 64 279 (Polychromatic418967fa.accept_10_3_4_9_1_15 3 64 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 64 279 (accept_3_5 2 64 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 64 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 64 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 64
  279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 63 279 (allA_succ_of_accept 62 63 279
  (Polychromatic418967fa.accept_11_7_8_4_1_718 62 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 63 279 (Polychromatic418967fa.accept_19_4_6_13_1_6335 61 63 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 63 279 3 20 21 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 63 279 (Polychromatic418967fa.accept_16_11_15_7_1_5654
  59 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 63 279
  (Polychromatic418967fa.accept_15_13_3_9_1_1482 58 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 63 279 3 19 21 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 56 63 279 (Polychromatic418967fa.accept_10_6_3_9_1_1207 56 63 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 63 279 (Polychromatic418967fa.accept_15_10_3_9_1_3285 55 63
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 63 279 9 6 7 31 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 63 279
  (Polychromatic418967fa.accept_15_8_3_9_1_4220 53 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 63 279 (Polychromatic418967fa.accept_29_23_5_18_1_17091 52 63 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 63 279 3 17 21 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 63 279 (Polychromatic418967fa.accept_14_8_7_13_1_4113
  50 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 63 279
  (Polychromatic418967fa.accept_19_11_6_13_1_3477 49 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 63 279 3 16 21 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 63 279 (Polychromatic418967fa.accept_13_8_11_6_1_1035 47 63 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 63 279 (Polychromatic418967fa.accept_10_6_3_9_1_1207 46 63 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 63 279 9 5 7 31 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 63 279
  (Polychromatic418967fa.accept_10_4_3_9_1_1262 44 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 63 279 (Polychromatic418967fa.accept_13_4_11_6_1_1033 43 63 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 63 279 3 14 21 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 63 279
  (Polychromatic418967fa.accept_25_16_13_4_1_11883 41 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 63 279 (Polychromatic418967fa.accept_11_7_8_4_1_718 40 63 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 63 279 3 13 21 93 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 63 279
  (Polychromatic418967fa.accept_15_8_3_9_1_4220 38 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 63 279 (Polychromatic418967fa.accept_17_3_12_7_1_4949 37 63 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 63 279 9 4 7 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 63 279 (Polychromatic418967fa.accept_15_5_3_9_1_283 35 63 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 63 279
  (Polychromatic418967fa.accept_10_4_3_9_1_1262 34 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 63 279 3 11 21 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 63 279 (Polychromatic418967fa.accept_23_9_17_3_1_3923 32 63 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 63 279 (Polychromatic418967fa.accept_13_5_11_6_1_505 31 63 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 63 279 3 10 21 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 63 279
  (Polychromatic418967fa.accept_11_7_8_4_1_718 29 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 63 279 (Polychromatic418967fa.accept_15_13_3_9_1_1482 28 63 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 63 279 9 3 7 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 63 279 (Polychromatic418967fa.accept_10_6_3_9_1_1207 26 63 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 63 279
  (Polychromatic418967fa.accept_15_10_3_9_1_3285 25 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 63 279 3 8 21 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 63 279 (Polychromatic418967fa.accept_11_1_8_4_1_717 23 63 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 63 279 (Polychromatic418967fa.accept_14_8_7_13_1_4113 22 63
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 63 279 3 7 21 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 63 279
  (Polychromatic418967fa.accept_14_6_7_13_1_3158 20 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 63 279 (Polychromatic418967fa.accept_16_3_15_7_1_3417 19 63 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 63 279 9 2 7 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 63 279 (Polychromatic418967fa.accept_13_4_11_6_1_1033 17 63 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 63 279
  (Polychromatic418967fa.accept_10_6_3_9_1_1207 16 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 63 279 3 5 21 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 63 279 (Polychromatic418967fa.accept_10_4_3_9_1_1262 14 63 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 63 279 (Polychromatic418967fa.accept_15_13_3_9_1_1482 13 63
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 63 279 3 4 21 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 63 279
  (Polychromatic418967fa.accept_16_11_15_7_1_5654 11 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 63 279 (Polychromatic418967fa.accept_15_10_3_9_1_3285 10 63 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 63 279 9 1 7 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 63 279 (Polychromatic418967fa.accept_13_8_11_6_1_1035 8 63 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 63 279
  (Polychromatic418967fa.accept_11_7_8_4_1_718 7 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 63 279 3 2 21 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 63 279 (Polychromatic418967fa.accept_13_5_11_6_1_505 5 63 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 63 279 (Polychromatic418967fa.accept_10_4_3_9_1_1262 4 63 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 63 279 3 1 21 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 63 279
  (Polychromatic418967fa.accept_17_2_12_7_1_7429 2 63 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 63 279 (Polychromatic418967fa.accept_11_1_8_4_1_717 1 63 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 63 279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 62 279 (allA_succ_of_accept 61 62 279 (accept_3_4 61 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 62 279 (Polychromatic418967fa.accept_18_6_8_9_1_1960 60 62 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 62 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 62 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 62 279 (accept_3_4 58 62 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 62 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 57
  62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 62 279
  (Polychromatic418967fa.accept_13_4_10_6_1_989 56 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 62 279 (accept_3_4 55 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  62 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 54 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 62 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 62 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 62 279 (accept_3_4 52 62 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 62 279 (Polychromatic418967fa.accept_10_1_2_9_1_152 51 62 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 62 279
  (Polychromatic418967fa.accept_19_12_5_13_1_14492 50 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 62 279 (accept_3_4 49 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 62 279 (Polychromatic418967fa.accept_13_9_10_6_1_1028 48 62 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 62 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 62 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 62 279 (accept_3_4 46 62 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 62 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 45
  62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 62 279
  (Polychromatic418967fa.accept_13_5_10_6_1_2361 44 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 62 279 (accept_3_4 43 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  62 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 42 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 62 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 62 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 62 279 (accept_3_4 40 62 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 62 279 (Polychromatic418967fa.accept_17_5_11_7_1_6146 39 62 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 62 279
  (Polychromatic418967fa.accept_13_12_10_6_1_3212 38 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 62 279 (accept_3_4 37 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  62 279 (Polychromatic418967fa.accept_11_3_7_4_1_1133 36 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 62 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 62 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 62 279 (accept_3_4 34 62 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 62 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 62 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 62 279
  (Polychromatic418967fa.accept_20_12_2_19_1_4286 32 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 31 62 279 31 1 2 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 30 62 279 (Polychromatic418967fa.accept_11_8_7_4_1_3011 30 62 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 62 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 62 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 62 279 (accept_3_4 28 62 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 62 279 (Polychromatic418967fa.accept_10_7_2_9_1_775
  27 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 62 279
  (Polychromatic418967fa.accept_14_12_6_13_1_3173 26 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 62 279 (accept_3_4 25 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  62 279 (Polychromatic418967fa.accept_18_6_8_9_1_1960 24 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 62 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 62 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 62 279 (accept_3_4 22 62 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 62 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 62 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 62 279
  (Polychromatic418967fa.accept_16_4_14_7_1_5641 20 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 62 279 (accept_3_4 19 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  62 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 18 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 62 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 62 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 62 279 (accept_3_4 16 62 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 62 279 (Polychromatic418967fa.accept_13_2_10_6_1_1676 15 62 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 62 279
  (Polychromatic418967fa.accept_11_3_7_4_1_1133 14 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 62 279 (accept_3_4 13 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  62 279 (Polychromatic418967fa.accept_13_12_10_6_1_3212 12 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 62 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 62 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 62 279 (accept_3_4 10 62 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 62 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 62 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 62 279
  (Polychromatic418967fa.accept_11_8_7_4_1_3011 8 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 62 279 (accept_3_4 7 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 62
  279 (Polychromatic418967fa.accept_12_6_2_3_1_354 6 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 62 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 62 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 62 279 (accept_3_4 4 62 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 62 279 (Polychromatic418967fa.accept_11_3_7_4_1_1133 3 62 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 62 279 (Polychromatic418967fa.accept_13_2_10_6_1_1676
  2 62 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 62 279 (accept_3_4 1 62
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 62
  279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 61 279 (allA_succ_of_accept 60 61 279
  (Polychromatic418967fa.accept_7_4_5_6_1_344 60 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 61 279 (accept_3_5 59 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  61 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 61 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 57 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 61 279 (accept_3_5 56 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 61 279 (Polychromatic418967fa.accept_10_5_1_9_1_791 55 61 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 61 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 54 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 61 279 (accept_3_5 53 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  61 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 61 279 (Polychromatic418967fa.accept_15_6_1_9_1_1476 51 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 61 279 (accept_3_5 50 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 61 279 (Polychromatic418967fa.accept_13_10_9_6_1_1026 49 61 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 61 279
  (Polychromatic418967fa.accept_10_8_1_9_1_413 48 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 61 279 (accept_3_5 47 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  61 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 61 279 (Polychromatic418967fa.accept_10_5_1_9_1_791 45 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 61 279 (accept_3_5 44 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 61 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 43 61 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 61 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 42 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 61 279 (accept_3_5 41 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  61 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 61 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 39 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 61 279 (accept_3_5 38 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 61 279 (Polychromatic418967fa.accept_15_7_1_9_1_1500 37 61 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 61 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 36 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 61 279 (accept_3_5 35 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  61 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 61 279 (Polychromatic418967fa.accept_12_9_1_3_1_350 33 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 61 279 (accept_3_5 32 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 61 279 (Polychromatic418967fa.accept_17_14_10_7_1_2670 31 61 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 61 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 30 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 61 279 (accept_3_5 29 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  61 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 61 279 (Polychromatic418967fa.accept_13_1_9_6_1_146 27 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 61 279 (accept_3_5 26 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 61 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 25 61 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 61 279
  (Polychromatic418967fa.accept_11_2_6_4_1_3028 24 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 61 279 (accept_3_5 23 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  61 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 61 279 (Polychromatic418967fa.accept_12_9_1_3_1_350 21 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 61 279 (accept_3_5 20 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 61 279 (Polychromatic418967fa.accept_25_19_11_4_1_17090 19 61 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 61 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 18 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 61 279 (accept_3_5 17 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  61 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 61 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 15 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 61 279 (accept_3_5 14 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 61 279 (Polychromatic418967fa.accept_11_2_6_4_1_3028 13 61 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 61 279
  (Polychromatic418967fa.accept_10_2_1_9_1_1248 12 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 61 279 (accept_3_5 11 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  61 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 61 279 (Polychromatic418967fa.accept_12_9_1_3_1_350 9 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 61 279 (accept_3_5 8 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 61 279 (Polychromatic418967fa.accept_13_7_9_6_1_148 7 61 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 61 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 61 279 (accept_3_5 5 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 61
  279 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 61 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 61 279 (Polychromatic418967fa.accept_13_3_9_6_1_502 3 61 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 61 279 (accept_3_5 2 61 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 61 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 1 61 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 61 279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 60 279 (allA_succ_of_accept 59 60 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 59 60 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 60 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 58 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 60 279 3 19 20 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 56 60 279 (Polychromatic418967fa.accept_16_8_12_7_1_2399 56 60 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 60 279 (Polychromatic418967fa.accept_18_1_6_9_1_2001 55 60 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 60 279 3 18 20 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 60 279
  (Polychromatic418967fa.accept_13_1_8_6_1_1016 53 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 60 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 52 60 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 60 279 3 17 20 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 60 279 (Polychromatic418967fa.accept_13_11_8_6_1_1023
  50 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 60 279
  (Polychromatic418967fa.accept_17_15_9_7_1_3816 49 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 60 279 3 16 20 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 60 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 47 60 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 60 279 (Polychromatic418967fa.accept_19_8_3_13_1_4863 46 60
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 60 279 3 15 20 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 60 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 44 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 60 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 43 60 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 60 279 3 14 20 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 60 279 (Polychromatic418967fa.accept_13_2_8_6_1_2390
  41 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 60 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 40 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 60 279 3 13 20 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 60 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 38 60 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 60 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 37 60 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 60 279 3 12 20 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 60 279
  (Polychromatic418967fa.accept_8_3_4_7_1_475 35 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 60 279 (Polychromatic418967fa.accept_16_2_12_7_1_3410 34 60 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 60 279 3 11 20 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 60 279 (Polychromatic418967fa.accept_11_10_5_4_1_711
  32 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 60 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 31 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 60 279 3 10 20 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 60 279 (Polychromatic418967fa.accept_19_10_3_13_1_6284 29 60 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 60 279 (Polychromatic418967fa.accept_13_2_8_6_1_2390 28 60 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 60 279 3 9 20 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 60 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 26 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 60 279 (Polychromatic418967fa.accept_18_7_6_9_1_4205 25 60 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 60 279 3 8 20 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 60 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 23 60 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 60 279
  (Polychromatic418967fa.accept_17_5_9_7_1_6185 22 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 60 279 3 7 20 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 60 279 (Polychromatic418967fa.accept_16_4_12_7_1_4475 20 60 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 60 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 19 60 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 60 279 3 6 20 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 60 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 17 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 60 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 16 60 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 60 279 3 5 20 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 60 279 (Polychromatic418967fa.accept_13_1_8_6_1_1016 14 60 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 60 279
  (Polychromatic418967fa.accept_18_13_6_9_1_4280 13 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 60 279 3 4 20 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 60 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 11 60 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 60 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 10 60 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 60 279 3 3 20 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 60 279
  (Polychromatic418967fa.accept_16_8_12_7_1_2399 8 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 60 279 (Polychromatic418967fa.accept_18_7_6_9_1_4205 7 60 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 60 279 3 2 20 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 60 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 5 60 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 60 279
  (Polychromatic418967fa.accept_16_4_12_7_1_4475 4 60 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 60 279 3 1 20 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 60 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 2 60 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 60 279 (Polychromatic418967fa.accept_13_1_8_6_1_1016 1 60 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 60
  279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 59 279 (allA_succ_of_accept 58 59 279
  (accept_3_4 58 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 59 279
  (Polychromatic418967fa.accept_12_9_11_3_1_772 57 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 59 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 59 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 59 279 (accept_3_4 55 59 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 59 279 (Polychromatic418967fa.accept_19_16_2_13_1_13234 54 59 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 59 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 53 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 59 279 (accept_3_4 52 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  59 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 51 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 59 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 50 59 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 59 279 (accept_3_4 49 59 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 59 279 (Polychromatic418967fa.accept_13_9_7_6_1_1673 48 59 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 59 279
  (Polychromatic418967fa.accept_16_15_11_7_1_6951 47 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 59 279 (accept_3_4 46 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  59 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 45 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 59 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 59 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 59 279 (accept_3_4 43 59 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 59 279 (Polychromatic418967fa.accept_15_12_14_9_1_778 42 59 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 59 279
  (Polychromatic418967fa.accept_25_16_9_4_1_17089 41 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 59 279 (accept_3_4 40 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  59 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 39 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 59 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 38 59 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 59 279 (accept_3_4 37 59 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 59 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 36 59 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 59 279
  (Polychromatic418967fa.accept_13_9_7_6_1_1673 35 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 59 279 (accept_3_4 34 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  59 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 33 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 59 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 59 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 59 279 (accept_3_4 31 59 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 59 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 30 59 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 59 279
  (Polychromatic418967fa.accept_19_10_2_13_1_9183 29 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 59 279 (accept_3_4 28 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  59 279 (Polychromatic418967fa.accept_13_1_7_6_1_142 27 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 59 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 59 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 59 279 (accept_3_4 25 59 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 59 279 (Polychromatic418967fa.accept_14_10_3_13_1_1530 24 59 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 59 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 23 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 59 279 (accept_3_4 22 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  59 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 21 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 59 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 59 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 59 279 (accept_3_4 19 59 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 59 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 18 59 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 59 279
  (Polychromatic418967fa.accept_13_4_7_6_1_2359 17 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 59 279 (accept_3_4 16 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  59 279 (Polychromatic418967fa.accept_16_15_11_7_1_6951 15 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 59 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 59 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 59 279 (accept_3_4 13 59 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 59 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 12 59 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 59 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 11 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 59 279 (accept_3_4 10 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  59 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 9 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 59 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 59 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 59 279 (accept_3_4 7 59 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 59 279 (Polychromatic418967fa.accept_15_6_14_9_1_1471 6 59 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 59 279 (Polychromatic418967fa.accept_15_5_14_9_1_274 5
  59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 59 279 (accept_3_4 4 59 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 59 279 (Polychromatic418967fa.accept_16_3_11_7_1_770 3
  59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 59 279
  (Polychromatic418967fa.accept_6_2_5_3_1_16 2 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 59 279 (accept_3_4 1 59 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 59
  279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 58 279 (allA_succ_of_accept 57 58 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 57 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 58 279 (accept_3_5 56 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  58 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 58 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 54 58 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 58 279 (accept_3_5 53 58 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 58 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 52 58 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 58 279
  (Polychromatic418967fa.accept_10_1_8_9_1_787 51 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 58 279 (accept_3_5 50 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  58 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 58 279 (Polychromatic418967fa.accept_15_3_13_9_1_3196 48 58 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 58 279 (accept_3_5 47 58 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 58 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 46 58 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 58 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 45 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 58 279 (accept_3_5 44 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  58 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 58 279 (Polychromatic418967fa.accept_12_6_10_3_1_1313 42 58 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 58 279 (accept_3_5 41 58 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 58 279 (Polychromatic418967fa.accept_11_7_3_4_1_729 40 58 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 58 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 39 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 58 279 (accept_3_5 38 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  58 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 58 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 36 58 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 58 279 (accept_3_5 35 58 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 58 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 34 58 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 58 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 33 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 58 279 (accept_3_5 32 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  58 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 58 279 (Polychromatic418967fa.accept_12_6_10_3_1_1313 30 58 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 58 279 (accept_3_5 29 58 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 58 279 (Polychromatic418967fa.accept_21_7_16_6_1_3516 28 58
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 58 279
  (Polychromatic418967fa.accept_10_7_8_9_1_785 27 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 58 279 (accept_3_5 26 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  58 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 58 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 24 58 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 58 279 (accept_3_5 23 58 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 58 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 22 58 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 58 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 58 279 (accept_3_5 20 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  58 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 58 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 18 58 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 58 279 (accept_3_5 17 58 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 58 279 (Polychromatic418967fa.accept_19_16_1_13_1_4860 16 58 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 58 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 15 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 58 279 (accept_3_5 14 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  58 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 58 279 (Polychromatic418967fa.accept_18_12_4_9_1_5452 12 58 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 58 279 (accept_3_5 11 58 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 58 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 10 58 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 58 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 58 279 (accept_3_5 8 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 58
  279 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 58 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 58 279 (Polychromatic418967fa.accept_12_6_10_3_1_1313 6 58 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 58 279 (accept_3_5 5 58 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 58 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 4 58 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 58 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 3 58
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 58 279 (accept_3_5 2 58 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 58 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 58
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 58
  279)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 57 279 (allA_succ_of_accept 56 57 279
  (Polychromatic418967fa.accept_13_4_5_6_1_3201 56 57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 57 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 55 57 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 57 279 3 18 19 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 57 279 (Polychromatic418967fa.accept_11_9_2_4_1_707 53
  57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 57 279
  (Polychromatic418967fa.accept_10_2_7_9_1_783 52 57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 57 279 3 17 19 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 57 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 50 57 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 57 279 (Polychromatic418967fa.accept_12_1_9_3_1_370 49 57 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 57 279 3 16 19 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 57 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 47 57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 57 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 57 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 57 279 3 15 19 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 57 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 44
  57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 57 279
  (Polychromatic418967fa.accept_12_7_9_3_1_767 43 57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 57 279 3 14 19 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 57 279 (Polychromatic418967fa.accept_12_5_9_3_1_85 41 57 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 57 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 40 57 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 57 279 3 13 19 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 57 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 38 57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 57 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 37 57 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 57 279 3 12 19 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 57 279 (Polychromatic418967fa.accept_12_11_9_3_1_792
  35 57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 57 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 34 57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 57 279 3 11 19 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 57 279 (Polychromatic418967fa.accept_10_2_7_9_1_783 32 57 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 57 279 (Polychromatic418967fa.accept_11_9_2_4_1_707 31 57 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 57 279 3 10 19 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 57 279
  (Polychromatic418967fa.accept_12_5_9_3_1_85 29 57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 57 279 (Polychromatic418967fa.accept_10_8_7_9_1_425 28 57 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 57 279 3 9 19 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 57 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 57 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 57 279
  (Polychromatic418967fa.accept_12_1_9_3_1_370 25 57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 57 279 3 8 19 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 57 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 23 57 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 57 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 57 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 57 279 3 7 19 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 57 279
  (Polychromatic418967fa.accept_11_9_2_4_1_707 20 57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 57 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 19 57 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 57 279 3 6 19 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 57 279 (Polychromatic418967fa.accept_11_6_2_4_1_1703 17 57 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 57 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 16 57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 57 279 3 5 19 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 57 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 57 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 57 279 (Polychromatic418967fa.accept_12_1_9_3_1_370 13 57 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 57 279 3 4 19 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 57 279
  (Polychromatic418967fa.accept_12_11_9_3_1_792 11 57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 57 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 57 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 57 279 3 3 19 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 57 279 (Polychromatic418967fa.accept_10_8_7_9_1_425 8 57 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 57 279
  (Polychromatic418967fa.accept_12_7_9_3_1_767 7 57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 57 279 3 2 19 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 57 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 5 57 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 57 279 (Polychromatic418967fa.accept_13_4_5_6_1_3201 4 57 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 57 279 3 1 19 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 57 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 2 57 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 57 279 (Polychromatic418967fa.accept_12_1_9_3_1_370 1 57 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 57 279))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  56 279 (allA_succ_of_accept 55 56 279 (accept_3_4 55 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 56 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 54 56 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 56 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 56 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 56 279 (accept_3_4 52 56 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 56 279 (Polychromatic418967fa.accept_15_6_11_9_1_3215
  51 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 56 279
  (Polychromatic418967fa.accept_13_11_4_6_1_1006 50 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 56 279 (accept_3_4 49 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  56 279 (Polychromatic418967fa.accept_13_9_4_6_1_1005 48 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 56 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 56 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 56 279 (accept_3_4 46 56 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 56 279 (Polychromatic418967fa.accept_10_5_6_9_1_2235 45 56 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 56 279
  (Polychromatic418967fa.accept_13_5_4_6_1_2371 44 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 56 279 (accept_3_4 43 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  56 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 42 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 56 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 56 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 56 279 (accept_3_4 40 56 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 56 279 (Polychromatic418967fa.accept_18_3_2_9_1_1013 39 56 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 56 279
  (Polychromatic418967fa.accept_25_13_6_4_1_17088 38 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 56 279 (accept_3_4 37 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  56 279 (Polychromatic418967fa.accept_13_10_4_6_1_3224 36 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 56 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 56 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 56 279 (accept_3_4 34 56 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 56 279 (Polychromatic418967fa.accept_10_3_6_9_1_779 33 56 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 56 279
  (Polychromatic418967fa.accept_15_2_11_9_1_263 32 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 56 279 (accept_3_4 31 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  56 279 (Polychromatic418967fa.accept_11_8_1_4_1_2318 30 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 56 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 56 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 56 279 (accept_3_4 28 56 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 56 279 (Polychromatic418967fa.accept_19_8_18_13_1_11803 27 56 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 56 279
  (Polychromatic418967fa.accept_17_9_5_7_1_3802 26 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 56 279 (accept_3_4 25 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  56 279 (Polychromatic418967fa.accept_13_11_4_6_1_1006 24 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 56 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 56 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 56 279 (accept_3_4 22 56 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 56 279 (Polychromatic418967fa.accept_15_6_11_9_1_3215 21 56 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 56 279
  (Polychromatic418967fa.accept_13_7_4_6_1_3221 20 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 56 279 (accept_3_4 19 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  56 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 18 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 56 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 56 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 56 279 (accept_3_4 16 56 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 56 279 (Polychromatic418967fa.accept_10_5_6_9_1_2235 15 56 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 56 279
  (Polychromatic418967fa.accept_19_14_18_13_1_7823 14 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 56 279 (accept_3_4 13 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 56 279 (Polychromatic418967fa.accept_16_12_8_7_1_4530 12 56 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 56 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 56 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 56 279 (accept_3_4 10 56 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 56 279 (Polychromatic418967fa.accept_13_9_4_6_1_1005 9
  56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 56 279
  (Polychromatic418967fa.accept_11_8_1_4_1_2318 8 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 56 279 (accept_3_4 7 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 56
  279 (Polychromatic418967fa.accept_12_6_8_3_1_82 6 56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 56 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 56 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 56 279 (accept_3_4 4 56 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 56 279 (Polychromatic418967fa.accept_10_3_6_9_1_779 3 56 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 56 279 (Polychromatic418967fa.accept_13_2_4_6_1_2356 2
  56 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 56 279 (accept_3_4 1 56 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 56 279))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 55 279 (allA_succ_of_accept 54 55 279 (Polychromatic418967fa.accept_10_4_5_9_1_1231 54 55 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 55 279 (accept_3_5 53 55 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 55 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 55 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 55 279
  (Polychromatic418967fa.accept_10_1_5_9_1_157 51 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 55 279 (accept_3_5 50 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  55 279 (Polychromatic418967fa.accept_13_10_3_6_1_1003 49 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 55 279 (Polychromatic418967fa.accept_13_9_3_6_1_1661 48 55 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 55 279 (accept_3_5 47 55 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 55 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 55 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 55 279
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 45 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 55 279 (accept_3_5 44 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  55 279 (Polychromatic418967fa.accept_22_21_11_15_1_14097 43 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 55 279 (Polychromatic418967fa.accept_15_12_10_9_1_798 42 55 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 55 279 (accept_3_5 41 55 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 55 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 55 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 55 279
  (Polychromatic418967fa.accept_18_3_1_9_1_1929 39 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 55 279 (accept_3_5 38 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  55 279 (Polychromatic418967fa.accept_17_3_4_7_1_1658 37 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 55 279 (Polychromatic418967fa.accept_10_6_5_9_1_1233 36 55 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 55 279 (accept_3_5 35 55 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 55 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 55 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 55 279
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 33 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 55 279 (accept_3_5 32 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  55 279 (Polychromatic418967fa.accept_10_1_5_9_1_157 31 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 55 279 (Polychromatic418967fa.accept_19_11_17_13_1_3458 30 55 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 55 279 (accept_3_5 29 55 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 55 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 55 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 55 279
  (Polychromatic418967fa.accept_13_1_3_6_1_158 27 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 55 279 (accept_3_5 26 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  55 279 (Polychromatic418967fa.accept_17_8_4_7_1_7442 25 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 55 279 (Polychromatic418967fa.accept_10_4_5_9_1_1231 24 55 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 55 279 (accept_3_5 23 55 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 55 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 55 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 55 279
  (Polychromatic418967fa.accept_10_1_5_9_1_157 21 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 55 279 (accept_3_5 20 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  55 279 (Polychromatic418967fa.accept_15_4_10_9_1_4298 19 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 55 279 (Polychromatic418967fa.accept_13_5_3_6_1_3278 18 55 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 55 279 (accept_3_5 17 55 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 55 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 55 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 55 279
  (Polychromatic418967fa.accept_19_15_17_13_1_4901 15 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 55 279 (accept_3_5 14 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 55 279 (Polychromatic418967fa.accept_23_13_9_3_1_17087 13 55 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 55 279 (Polychromatic418967fa.accept_15_12_10_9_1_798 12 55
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 55 279 (accept_3_5 11 55 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 55 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 10
  55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 55 279
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 9 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 55 279 (accept_3_5 8 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 55
  279 (Polychromatic418967fa.accept_19_7_17_13_1_9166 7 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 55 279 (Polychromatic418967fa.accept_10_6_5_9_1_1233 6 55 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 55 279 (accept_3_5 5 55 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 55 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 55 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 55 279
  (Polychromatic418967fa.accept_15_3_10_9_1_769 3 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 55 279 (accept_3_5 2 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 55
  279 (Polychromatic418967fa.accept_10_1_5_9_1_157 1 55 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 55 279))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 54 279 (allA_succ_of_accept 53 54
  279 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 54 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 54 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 52 54 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 54 279 3 17 18 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 54 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 50
  54 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 54 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 49 54 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 54 279 3 16 18 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 54 279 (Polychromatic418967fa.accept_13_8_2_6_1_2385 47 54 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 54 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 46 54 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 54 279 9 5 6 31 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 54 279
  (Polychromatic418967fa.accept_12_8_6_3_1_366 44 54 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 54 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 43 54 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 54 279 3 14 18 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 54 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 54
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 54 279
  (Polychromatic418967fa.accept_12_4_6_3_1_332 40 54 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 54 279 3 13 18 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 54 279 (Polychromatic418967fa.accept_10_8_4_9_1_1229 38 54 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 54 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 54 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 54 279 9 4 6 31 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 54 279
  (Polychromatic418967fa.accept_10_5_4_9_1_420 35 54 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 54 279 (Polychromatic418967fa.accept_12_10_6_3_1_786 34 54 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 54 279 3 11 18 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 54 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 32
  54 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 54 279
  (Polychromatic418967fa.accept_16_15_6_7_1_4512 31 54 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 54 279 3 10 18 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 54 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 54 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 54 279 (Polychromatic418967fa.accept_10_8_4_9_1_1229 28 54 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 54 279 9 3 6 31 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 54 279
  (Polychromatic418967fa.accept_12_2_6_3_1_331 26 54 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 54 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 54 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 54 279 3 8 18 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 54 279 (Polychromatic418967fa.accept_10_3_4_9_1_15 23 54 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 54 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 22 54 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 54 279 3 7 18 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 54 279 (Polychromatic418967fa.accept_12_8_6_3_1_366 20 54 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 54 279 (Polychromatic418967fa.accept_21_19_12_6_1_6689 19 54
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 54 279 9 2 6 31 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 54 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 17 54 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 54 279 (Polychromatic418967fa.accept_11_5_10_4_1_1157 16 54 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 54 279 3 5 18 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 54 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 14 54 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 54 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 13 54 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 54 279 3 4 18 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 54 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 11 54 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 54 279 (Polychromatic418967fa.accept_12_10_6_3_1_786 10 54 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 54 279 9 1 6 31 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 54 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 8 54 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 54 279 (Polychromatic418967fa.accept_21_7_12_6_1_3624 7 54 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 54 279 3 2 18 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 54 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 54 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 54 279
  (Polychromatic418967fa.accept_7_4_5_6_1_344 4 54 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 54 279 3 1 18 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 54 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 2 54 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 54 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 54 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 54
  279)))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 53 279 (allA_succ_of_accept 52 53 279 (accept_3_4
  52 53 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 53 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 51 53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 53 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 50 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 53 279 (accept_3_4 49 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 53 279 (Polychromatic418967fa.accept_13_9_1_6_1_510 48 53 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 53 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 47
  53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 53 279 (accept_3_4 46 53
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 53 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 45 53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 53 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 53 279 (accept_3_4 43 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 53 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 53 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 53 279 (Polychromatic418967fa.accept_13_2_1_6_1_2365
  41 53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 53 279 (accept_3_4 40
  53 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 53 279
  (Polychromatic418967fa.accept_21_18_11_6_1_8245 39 53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 53 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 53 279 (accept_3_4 37 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 53 279 (Polychromatic418967fa.accept_10_6_3_9_1_1207 36 53 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 53 279 (Polychromatic418967fa.accept_11_2_9_4_1_310
  35 53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 53 279 (accept_3_4 34
  53 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 53 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 33 53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 53 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 53 279 (accept_3_4 31 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 53 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 53 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 53 279 (Polychromatic418967fa.accept_13_3_1_6_1_509
  29 53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 53 279 (accept_3_4 28
  53 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 53 279
  (Polychromatic418967fa.accept_16_11_5_7_1_2395 27 53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 53 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 53 279 (accept_3_4 25 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 53 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 24 53 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 53 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 23
  53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 53 279 (accept_3_4 22 53
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 53 279
  (Polychromatic418967fa.accept_12_9_5_3_1_782 21 53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 53 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 53 279 (accept_3_4 19 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 53 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 53 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 53 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 17
  53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 53 279 (accept_3_4 16 53
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 53 279
  (Polychromatic418967fa.accept_13_2_1_6_1_2365 15 53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 53 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 53 279 (accept_3_4 13 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 53 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 12 53 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 53 279 (Polychromatic418967fa.accept_16_11_5_7_1_2395
  11 53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 53 279 (accept_3_4 10
  53 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 53 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 9 53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 53 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 53 279 (accept_3_4 7 53 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 53 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 53 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 53 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 5
  53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 53 279 (accept_3_4 4 53 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 53 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 3
  53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 53 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 2 53 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 53 279 (accept_3_4 1 53 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 53
  279))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 52 279 (allA_succ_of_accept 51 52 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 51 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 52 279 (accept_3_5 50 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  52 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 52 279 (Polychromatic418967fa.accept_18_12_16_9_1_4198 48 52 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 52 279 (accept_3_5 47 52 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 52 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 46 52 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 52 279
  (Polychromatic418967fa.accept_11_1_8_4_1_717 45 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 52 279 (accept_3_5 44 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  52 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 52 279 (Polychromatic418967fa.accept_12_6_4_3_1_361 42 52 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 52 279 (accept_3_5 41 52 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 52 279 (Polychromatic418967fa.accept_11_7_8_4_1_718 40 52 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 52 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 39 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 52 279 (accept_3_5 38 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  52 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 52 279 (Polychromatic418967fa.accept_21_15_10_6_1_11306 36 52 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 52 279 (accept_3_5 35 52 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 52 279 (Polychromatic418967fa.accept_11_1_8_4_1_717 34 52 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 52 279
  (Polychromatic418967fa.accept_18_15_16_9_1_4299 33 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 52 279 (accept_3_5 32 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  52 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 52 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 30 52 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 52 279 (accept_3_5 29 52 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 52 279 (Polychromatic418967fa.accept_15_13_7_9_1_3210 28 52 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 52 279
  (Polychromatic418967fa.accept_8_3_4_7_1_475 27 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 52 279 (accept_3_5 26 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  52 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 52 279 (Polychromatic418967fa.accept_16_8_4_7_1_3390 24 52 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 52 279 (accept_3_5 23 52 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 52 279 (Polychromatic418967fa.accept_20_2_12_19_1_11651 22 52 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 52 279
  (Polychromatic418967fa.accept_10_1_2_9_1_152 21 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 52 279 (accept_3_5 20 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  52 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 52 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 18 52 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 52 279 (accept_3_5 17 52 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 52 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 16 52 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 52 279
  (Polychromatic418967fa.accept_18_15_16_9_1_4299 15 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 52 279 (accept_3_5 14 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  52 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 52 279 (Polychromatic418967fa.accept_11_1_8_4_1_717 12 52 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 52 279 (accept_3_5 11 52 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 52 279 (Polychromatic418967fa.accept_17_10_1_7_1_4954 10 52 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 52 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 9 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 52 279 (accept_3_5 8 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 52
  279 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 52 279 (Polychromatic418967fa.accept_12_6_4_3_1_361 6 52 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 52 279 (accept_3_5 5 52 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 52 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 4 52 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 52 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 3
  52 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 52 279 (accept_3_5 2 52 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 52 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 52
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 52
  279)))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 51 279 (allA_succ_of_accept 50 51 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 50 51 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 51 279 (Polychromatic418967fa.accept_13_10_12_6_1_991 49 51 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 51 279 3 16 17 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 51 279 (Polychromatic418967fa.accept_11_3_7_4_1_1133
  47 51 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 51 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 46 51 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 51 279 3 15 17 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 51 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 44 51 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 51 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 43 51 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 51 279 3 14 17 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 51 279
  (Polychromatic418967fa.accept_11_8_7_4_1_3011 41 51 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 51 279 (Polychromatic418967fa.accept_18_4_15_9_1_6882 40 51 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 51 279 3 13 17 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 51 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 38
  51 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 51 279
  (Polychromatic418967fa.accept_21_16_9_6_1_8335 37 51 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 51 279 3 12 17 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 51 279 (Polychromatic418967fa.accept_10_5_1_9_1_791 35 51 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 51 279 (Polychromatic418967fa.accept_15_4_6_9_1_2269 34 51 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 51 279 3 11 17 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 51 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 32 51 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 51 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 31 51 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 51 279 3 10 17 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 51 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 29
  51 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 51 279
  (Polychromatic418967fa.accept_8_4_3_7_1_491 28 51 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 51 279 3 9 17 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 51 279 (Polychromatic418967fa.accept_15_11_6_9_1_3236 26 51 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 51 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 25 51 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 51 279 3 8 17 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 51 279
  (Polychromatic418967fa.accept_13_10_12_6_1_991 23 51 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 51 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 22 51 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 51 279 3 7 17 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 51 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 20 51 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 51 279
  (Polychromatic418967fa.accept_11_8_7_4_1_3011 19 51 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 51 279 3 6 17 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 51 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 17 51 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 51 279 (Polychromatic418967fa.accept_15_1_6_9_1_254 16 51 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 51 279 3 5 17 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 51 279
  (Polychromatic418967fa.accept_11_3_7_4_1_1133 14 51 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 51 279 (Polychromatic418967fa.accept_21_13_9_6_1_1190 13 51 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 51 279 3 4 17 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 51 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 11 51 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 51 279
  (Polychromatic418967fa.accept_7_3_2_6_1_56 10 51 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 51 279 3 3 17 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 51 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 8 51 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 51 279 (Polychromatic418967fa.accept_13_7_12_6_1_1039 7 51 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 51 279 3 2 17 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 51 279
  (Polychromatic418967fa.accept_10_5_1_9_1_791 5 51 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 51 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 4 51 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 51 279 3 1 17 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 51 279 (Polychromatic418967fa.accept_10_2_1_9_1_1248 2 51 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 51 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 1 51 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 51 279))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 50 279 (allA_succ_of_accept 49 50 279
  (accept_3_4 49 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 50 279
  (Polychromatic418967fa.accept_15_3_5_9_1_764 48 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 50 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 50 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 50 279 (accept_3_4 46 50 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 50 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 50 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 50 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 44
  50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 50 279 (accept_3_4 43 50
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 50 279
  (Polychromatic418967fa.accept_12_6_2_3_1_354 42 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 50 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 50 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 50 279 (accept_3_4 40 50 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 50 279 (Polychromatic418967fa.accept_18_3_14_9_1_4264 39 50 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 50 279
  (Polychromatic418967fa.accept_23_15_4_3_1_12418 38 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 50 279 (accept_3_4 37 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  50 279 (Polychromatic418967fa.accept_20_16_10_19_1_10100 36 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 50 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 50 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 50 279 (accept_3_4 34 50 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 50 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 50 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 50 279
  (Polychromatic418967fa.accept_22_10_6_15_1_17086 32 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 50 279 (accept_3_4 31 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 50 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 30 50 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 50 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 50 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 50 279 (accept_3_4 28 50 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 50 279 (Polychromatic418967fa.accept_15_12_5_9_1_3234
  27 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 50 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 26 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 50 279 (accept_3_4 25 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  50 279 (Polychromatic418967fa.accept_11_2_6_4_1_3028 24 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 50 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 50 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 50 279 (accept_3_4 22 50 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 50 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 50 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 50 279
  (Polychromatic418967fa.accept_17_3_16_7_1_5014 20 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 50 279 (accept_3_4 19 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  50 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 18 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 50 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 50 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 50 279 (accept_3_4 16 50 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 50 279 (Polychromatic418967fa.accept_20_15_10_19_1_10068 15 50 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 50 279
  (Polychromatic418967fa.accept_15_14_5_9_1_2284 14 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 50 279 (accept_3_4 13 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  50 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 12 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 50 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 50 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 50 279 (accept_3_4 10 50 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 50 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 50 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 50 279
  (Polychromatic418967fa.accept_13_8_11_6_1_1035 8 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 50 279 (accept_3_4 7 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 50
  279 (Polychromatic418967fa.accept_12_6_2_3_1_354 6 50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 50 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 50 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 50 279 (accept_3_4 4 50 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 50 279 (Polychromatic418967fa.accept_15_3_5_9_1_764 3 50 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 50 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 2
  50 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 50 279 (accept_3_4 1 50 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 50 279)))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  49 279 (allA_succ_of_accept 48 49 279 (Polychromatic418967fa.accept_13_9_10_6_1_1028 48 49 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 49 279 (accept_3_5 47 49 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 49 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 49 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 49 279
  (Polychromatic418967fa.accept_12_9_1_3_1_350 45 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 49 279 (accept_3_5 44 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  49 279 (Polychromatic418967fa.accept_11_10_5_4_1_711 43 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 49 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 49 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 49 279 (accept_3_5 41 49 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 49 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 49 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 49 279
  (Polychromatic418967fa.accept_17_5_15_7_1_4992 39 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 49 279 (accept_3_5 38 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  49 279 (Polychromatic418967fa.accept_21_16_7_6_1_6687 37 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 49 279 (Polychromatic418967fa.accept_14_8_7_13_1_4113 36 49 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 49 279 (accept_3_5 35 49 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 49 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 49 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 49 279
  (Polychromatic418967fa.accept_12_9_1_3_1_350 33 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 49 279 (accept_3_5 32 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  49 279 (Polychromatic418967fa.accept_13_5_10_6_1_2361 31 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 49 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 49 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 49 279 (accept_3_5 29 49 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 49 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 49 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 49 279
  (Polychromatic418967fa.accept_15_12_4_9_1_3204 27 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 49 279 (accept_3_5 26 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  49 279 (Polychromatic418967fa.accept_13_12_10_6_1_3212 25 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 49 279 (Polychromatic418967fa.accept_16_8_1_7_1_2355 24 49 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 49 279 (accept_3_5 23 49 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 49 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 49 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 49 279
  (Polychromatic418967fa.accept_11_10_5_4_1_711 21 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 49 279 (accept_3_5 20 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  49 279 (Polychromatic418967fa.accept_17_2_15_7_1_6213 19 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 49 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 49 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 49 279 (accept_3_5 17 49 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 49 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 49 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 49 279
  (Polychromatic418967fa.accept_13_2_10_6_1_1676 15 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 49 279 (accept_3_5 14 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  49 279 (Polychromatic418967fa.accept_15_13_4_9_1_2283 13 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 49 279 (Polychromatic418967fa.accept_13_12_10_6_1_3212 12 49 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 49 279 (accept_3_5 11 49 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 49 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 49 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 49 279
  (Polychromatic418967fa.accept_12_9_1_3_1_350 9 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 49 279 (accept_3_5 8 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 49
  279 (Polychromatic418967fa.accept_19_7_11_13_1_11853 7 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 49 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 49 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 49 279 (accept_3_5 5 49 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 49 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 49 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 49 279
  (Polychromatic418967fa.accept_13_3_10_6_1_2382 3 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 49 279 (accept_3_5 2 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 49
  279 (Polychromatic418967fa.accept_14_1_7_13_1_333 1 49 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 49 279))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 48 279 (allA_succ_of_accept
  47 48 279 (Polychromatic418967fa.accept_10_7_8_9_1_785 47 48 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 48 279 (Polychromatic418967fa.accept_13_7_9_6_1_148 46 48 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 48 279 3 15 16 93 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 48 279
  (Polychromatic418967fa.accept_10_4_8_9_1_784 44 48 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 48 279 (Polychromatic418967fa.accept_13_4_9_6_1_2376 43 48 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 48 279 3 14 16 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 48 279 (Polychromatic418967fa.accept_10_1_8_9_1_787 41
  48 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 48 279
  (Polychromatic418967fa.accept_13_1_9_6_1_146 40 48 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 48 279 3 13 16 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 48 279 (Polychromatic418967fa.accept_15_8_3_9_1_4220 38 48 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 48 279 (Polychromatic418967fa.accept_10_7_8_9_1_785 37 48 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 48 279 3 12 16 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 48 279
  (Polychromatic418967fa.accept_14_7_6_13_1_4111 35 48 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 48 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 34 48 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 48 279 3 11 16 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 48 279
  (Polychromatic418967fa.accept_22_10_4_15_1_17085 32 48 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 48 279 (Polychromatic418967fa.accept_10_1_8_9_1_787 31 48 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 48 279 3 10 16 93 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 48 279
  (Polychromatic418967fa.accept_13_3_9_6_1_502 29 48 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 48 279 (Polychromatic418967fa.accept_13_2_9_6_1_501 28 48 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 48 279 3 9 16 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 48 279 (Polychromatic418967fa.accept_14_12_6_13_1_3173 26 48
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 48 279
  (Polychromatic418967fa.accept_15_10_3_9_1_3285 25 48 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 48 279 3 8 16 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 48 279 (Polychromatic418967fa.accept_13_10_9_6_1_1026 23 48 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 48 279 (Polychromatic418967fa.accept_18_4_12_9_1_2011 22 48
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 48 279 3 7 16 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 48 279
  (Polychromatic418967fa.accept_13_7_9_6_1_148 20 48 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 48 279 (Polychromatic418967fa.accept_14_5_6_13_1_3145 19 48 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 48 279 3 6 16 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 48 279 (Polychromatic418967fa.accept_10_7_8_9_1_785 17 48 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 48 279
  (Polychromatic418967fa.accept_13_3_9_6_1_502 16 48 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 48 279 3 5 16 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 48 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 14 48 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 48 279 (Polychromatic418967fa.accept_15_13_3_9_1_1482 13 48
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 48 279 3 4 16 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 48 279
  (Polychromatic418967fa.accept_10_1_8_9_1_787 11 48 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 48 279 (Polychromatic418967fa.accept_13_10_9_6_1_1026 10 48 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 48 279 3 3 16 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 48 279 (Polychromatic418967fa.accept_15_8_3_9_1_4220 8 48 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 48 279
  (Polychromatic418967fa.accept_10_7_8_9_1_785 7 48 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 48 279 3 2 16 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 48 279 (Polychromatic418967fa.accept_14_5_6_13_1_3145 5 48 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 48 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 4 48 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 48 279 3 1 16 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 48 279
  (Polychromatic418967fa.accept_13_2_9_6_1_501 2 48 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 48 279 (Polychromatic418967fa.accept_10_1_8_9_1_787 1 48 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 48 279)))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 47 279
  (allA_succ_of_accept 46 47 279 (accept_3_4 46 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  47 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 45 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 47 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 47 279 (accept_3_4 43 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 47 279 (Polychromatic418967fa.accept_10_2_7_9_1_783 42 47 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 47 279
  (Polychromatic418967fa.accept_13_2_8_6_1_2390 41 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 47 279 (accept_3_4 40 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  47 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 39 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 47 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 38 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 47 279 (accept_3_4 37 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 47 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 36 47 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 47 279
  (Polychromatic418967fa.accept_16_3_15_7_1_3417 35 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 47 279 (accept_3_4 34 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  47 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 33 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 47 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 47 279 (accept_3_4 31 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 47 279 (Polychromatic418967fa.accept_16_14_15_7_1_5655 30 47 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 47 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 29 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 47 279 (accept_3_4 28 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  47 279 (Polychromatic418967fa.accept_13_1_8_6_1_1016 27 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 47 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 47 279 (accept_3_4 25 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 47 279 (Polychromatic418967fa.accept_13_11_8_6_1_1023 24 47 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 47 279
  (Polychromatic418967fa.accept_15_8_2_9_1_3200 23 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 47 279 (accept_3_4 22 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  47 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 21 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 47 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 47 279 (accept_3_4 19 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 47 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 18 47 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 47 279
  (Polychromatic418967fa.accept_19_17_9_13_1_6325 17 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 47 279 (accept_3_4 16 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  47 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 15 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 47 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 47 279 (accept_3_4 13 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 47 279 (Polychromatic418967fa.accept_10_2_7_9_1_783 12 47 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 47 279
  (Polychromatic418967fa.accept_7_4_5_6_1_344 11 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 47 279 (accept_3_4 10 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  47 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 9 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 47 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 47 279 (accept_3_4 7 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 47 279 (Polychromatic418967fa.accept_14_6_5_13_1_367 6 47 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 47 279
  (Polychromatic418967fa.accept_19_5_9_13_1_13230 5 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 47 279 (accept_3_4 4 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 47
  279 (Polychromatic418967fa.accept_16_3_15_7_1_3417 3 47 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 47 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 47 279 (accept_3_4 1 47 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 47 279))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 46 279
  (allA_succ_of_accept 45 46 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 46 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 46 279 (accept_3_5 44 46 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 46 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 46 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 46 279 (Polychromatic418967fa.accept_11_9_2_4_1_707
  42 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 46 279 (accept_3_5 41
  46 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 46 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 40 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 46 279 (Polychromatic418967fa.accept_11_6_2_4_1_1703 39 46 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 46 279 (accept_3_5 38 46 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 46 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 46 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 46 279 (Polychromatic418967fa.accept_15_6_1_9_1_1476
  36 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 46 279 (accept_3_5 35
  46 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 46 279
  (Polychromatic418967fa.accept_20_14_6_19_1_10095 34 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 46 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 46 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 46 279 (accept_3_5 32 46 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 46 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 46 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 46 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 30 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 46 279 (accept_3_5 29 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  46 279 (Polychromatic418967fa.accept_11_6_2_4_1_1703 28 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 46 279 (Polychromatic418967fa.accept_13_1_7_6_1_142 27 46 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 46 279 (accept_3_5 26 46 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 46 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 46 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 46 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 24 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 46 279 (accept_3_5 23 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  46 279 (Polychromatic418967fa.accept_13_9_7_6_1_1673 22 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 46 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 46 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 46 279 (accept_3_5 20 46 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 46 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 46 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 46 279
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 18 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 46 279 (accept_3_5 17 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  46 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 16 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 46 279 (Polychromatic418967fa.accept_10_5_6_9_1_2235 15 46 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 46 279 (accept_3_5 14 46 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 46 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 46 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 46 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 12 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 46 279 (accept_3_5 11 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  46 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 10 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 46 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 46 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 46 279 (accept_3_5 8 46 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 46 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 46 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 46 279
  (Polychromatic418967fa.accept_11_6_2_4_1_1703 6 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 46 279 (accept_3_5 5 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 46
  279 (Polychromatic418967fa.accept_13_4_7_6_1_2359 4 46 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 46 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 3 46 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 46 279 (accept_3_5 2 46 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 46 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 46 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 46 279))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 45 279 (allA_succ_of_accept 44 45 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 44 45 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 45 279
  (Polychromatic418967fa.accept_12_7_9_3_1_767 43 45 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 45 279 3 14 15 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 45 279 (Polychromatic418967fa.accept_10_1_5_9_1_157 41 45 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 45 279 (Polychromatic418967fa.accept_19_2_7_13_1_2337 40 45
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 45 279 3 13 15 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 45 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 38 45 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 45 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 37 45 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 45 279 9 4 5 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 45 279 (Polychromatic418967fa.accept_12_11_9_3_1_792 35 45 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 45 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 34 45 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 45 279 3 11 15 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 45 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 32 45 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 45 279 (Polychromatic418967fa.accept_10_1_5_9_1_157 31 45 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 45 279 3 10 15 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 45 279
  (Polychromatic418967fa.accept_12_5_9_3_1_85 29 45 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 45 279 (Polychromatic418967fa.accept_19_9_7_13_1_7780 28 45 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 45 279 9 3 5 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 45 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 45 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 45 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 25 45 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 45 279 3 8 15 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 45 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 23 45 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 45 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 45 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 45 279 3 7 15 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 45 279
  (Polychromatic418967fa.accept_16_4_13_7_1_4522 20 45 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 45 279 (Polychromatic418967fa.accept_11_8_1_4_1_2318 19 45 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 45 279 9 2 5 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 45 279 (Polychromatic418967fa.accept_12_5_9_3_1_85 17 45 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 45 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 16 45 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 45 279 3 5 15 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 45 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 45 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 45 279 (Polychromatic418967fa.accept_12_1_9_3_1_370 13 45 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 45 279 3 4 15 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 45 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 11 45 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 45 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 45 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 45 279 9 1 5 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 45 279 (Polychromatic418967fa.accept_11_8_1_4_1_2318 8 45 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 45 279
  (Polychromatic418967fa.accept_12_7_9_3_1_767 7 45 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 45 279 3 2 15 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 45 279 (Polychromatic418967fa.accept_12_5_9_3_1_85 5 45 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 45 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 4 45 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 45 279 3 1 15 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 45 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 2 45 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 45 279 (Polychromatic418967fa.accept_10_1_5_9_1_157 1 45 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 45 279))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 44 279
  (allA_succ_of_accept 43 44 279 (accept_3_4 43 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  44 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 42 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 44 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 44 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 44 279 (accept_3_4 40 44 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 44 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 39 44 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 44 279
  (Polychromatic418967fa.accept_7_3_2_6_1_56 38 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 44 279 (accept_3_4 37 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  44 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 36 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 44 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 44 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 44 279 (accept_3_4 34 44 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 44 279 (Polychromatic418967fa.accept_10_3_4_9_1_15 33 44 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 44 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 32 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 44 279 (accept_3_4 31 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  44 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 30 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 44 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 44 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 44 279 (accept_3_4 28 44 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 44 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 27 44 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 44 279
  (Polychromatic418967fa.accept_19_7_6_13_1_6322 26 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 44 279 (accept_3_4 25 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  44 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 24 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 44 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 44 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 44 279 (accept_3_4 22 44 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 44 279 (Polychromatic418967fa.accept_15_6_14_9_1_1471 21 44 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 44 279
  (Polychromatic418967fa.accept_15_5_14_9_1_274 20 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 44 279 (accept_3_4 19 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  44 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 18 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 44 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 44 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 44 279 (accept_3_4 16 44 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 44 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 15 44 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 44 279
  (Polychromatic418967fa.accept_13_1_5_6_1_1048 14 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 44 279 (accept_3_4 13 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  44 279 (Polychromatic418967fa.accept_13_12_5_6_1_1050 12 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 44 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 44 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 44 279 (accept_3_4 10 44 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 44 279 (Polychromatic418967fa.accept_19_9_6_13_1_10587 9 44 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 44 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 8 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 44 279 (accept_3_4 7 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 44
  279 (Polychromatic418967fa.accept_12_6_8_3_1_82 6 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 44 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 44 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 44 279 (accept_3_4 4 44 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 44 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 3 44 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 44 279 (Polychromatic418967fa.accept_16_2_12_7_1_3410
  2 44 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 44 279 (accept_3_4 1 44
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 44 279)))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  43 279 (allA_succ_of_accept 42 43 279 (Polychromatic418967fa.accept_18_6_7_9_1_4250 42 43 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 43 279 (accept_3_5 41 43 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 43 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 43 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 43 279
  (Polychromatic418967fa.accept_17_5_9_7_1_6185 39 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 43 279 (accept_3_5 38 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  43 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 37 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 43 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 36 43 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 43 279 (accept_3_5 35 43 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 43 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 43 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 43 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 33 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 43 279 (accept_3_5 32 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  43 279 (Polychromatic418967fa.accept_13_5_4_6_1_2371 31 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 43 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 30 43 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 43 279 (accept_3_5 29 43 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 43 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 43 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 43 279
  (Polychromatic418967fa.accept_11_5_10_4_1_1157 27 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 43 279 (accept_3_5 26 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  43 279 (Polychromatic418967fa.accept_23_2_20_3_1_17084 25 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 43 279 (Polychromatic418967fa.accept_10_4_3_9_1_1262 24 43 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 43 279 (accept_3_5 23 43 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 43 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 43 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 43 279
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 21 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 43 279 (accept_3_5 20 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  43 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 19 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 43 279 (Polychromatic418967fa.accept_13_5_4_6_1_2371 18 43 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 43 279 (accept_3_5 17 43 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 43 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 43 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 43 279
  (Polychromatic418967fa.accept_13_2_4_6_1_2356 15 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 43 279 (accept_3_5 14 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  43 279 (Polychromatic418967fa.accept_27_13_16_9_1_17083 13 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 43 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 12 43 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 43 279 (accept_3_5 11 43 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 43 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 43 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 43 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 9 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 43 279 (accept_3_5 8 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 43
  279 (Polychromatic418967fa.accept_13_7_4_6_1_3221 7 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 43 279 (Polychromatic418967fa.accept_10_6_3_9_1_1207 6 43 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 43 279 (accept_3_5 5 43 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 43 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 43 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 43 279
  (Polychromatic418967fa.accept_15_3_13_9_1_3196 3 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 43 279 (accept_3_5 2 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 43
  279 (Polychromatic418967fa.accept_23_1_20_3_1_12357 1 43 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 43 279))))))))))))))))))))))))))))))))))))))))))) (allB_succ 42 279 (allA_succ_of_accept 41 42
  279 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 42 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 42 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 40 42 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 42 279 3 13 14 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 42 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 38
  42 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 42 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 37 42 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 42 279 3 12 14 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 42 279 (Polychromatic418967fa.accept_11_2_9_4_1_310 35 42 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 42 279 (Polychromatic418967fa.accept_12_10_6_3_1_786 34 42 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 42 279 3 11 14 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 42 279
  (Polychromatic418967fa.accept_12_8_6_3_1_366 32 42 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 42 279 (Polychromatic418967fa.accept_10_1_2_9_1_152 31 42 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 42 279 3 10 14 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 42 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 42
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 42 279
  (Polychromatic418967fa.accept_12_4_6_3_1_332 28 42 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 42 279 3 9 14 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 42 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 26 42 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 42 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 42 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 42 279 3 8 14 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 42 279
  (Polychromatic418967fa.accept_13_10_3_6_1_1003 23 42 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 42 279 (Polychromatic418967fa.accept_12_10_6_3_1_786 22 42 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 42 279 3 7 14 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 42 279 (Polychromatic418967fa.accept_12_8_6_3_1_366 20 42 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 42 279
  (Polychromatic418967fa.accept_15_4_12_9_1_773 19 42 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 42 279 3 6 14 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 42 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 42 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 42 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 16 42 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 42 279 3 5 14 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 42 279
  (Polychromatic418967fa.accept_12_2_6_3_1_331 14 42 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 42 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 42 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 42 279 3 4 14 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 42 279 (Polychromatic418967fa.accept_10_1_2_9_1_152 11 42 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 42 279
  (Polychromatic418967fa.accept_12_10_6_3_1_786 10 42 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 42 279 3 3 14 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 42 279 (Polychromatic418967fa.accept_12_8_6_3_1_366 8 42 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 42 279 (Polychromatic418967fa.accept_10_7_2_9_1_775 7 42 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 42 279 3 2 14 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 42 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 5 42 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 42 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 4 42 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 42 279 3 1 14 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 42 279 (Polychromatic418967fa.accept_11_2_9_4_1_310 2 42 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 42 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 1 42 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 42 279)))))))))))))))))))))))))))))))))))))))))) (allB_succ 41 279 (allA_succ_of_accept 40 41 279
  (accept_3_4 40 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 41 279
  (Polychromatic418967fa.accept_21_18_20_6_1_6640 39 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 41 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 41 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 41 279 (accept_3_4 37 41 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 41 279 (Polychromatic418967fa.accept_13_10_2_6_1_1044 36 41 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 41 279
  (Polychromatic418967fa.accept_10_5_1_9_1_791 35 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 41 279 (accept_3_4 34 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  41 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 33 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 41 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 41 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 41 279 (accept_3_4 31 41 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 41 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 41 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 41 279
  (Polychromatic418967fa.accept_11_7_8_4_1_718 29 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 41 279 (accept_3_4 28 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  41 279 (Polychromatic418967fa.accept_13_1_2_6_1_515 27 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 41 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 41 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 41 279 (accept_3_4 25 41 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 41 279 (Polychromatic418967fa.accept_16_8_9_7_1_768 24 41 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 41 279
  (Polychromatic418967fa.accept_11_1_8_4_1_717 23 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 41 279 (accept_3_4 22 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  41 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 21 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 41 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 41 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 41 279 (accept_3_4 19 41 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 41 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 41 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 41 279
  (Polychromatic418967fa.accept_13_4_2_6_1_1043 17 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 41 279 (accept_3_4 16 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  41 279 (Polychromatic418967fa.accept_10_5_1_9_1_791 15 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 41 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 41 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 41 279 (accept_3_4 13 41 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 41 279 (Polychromatic418967fa.accept_10_2_1_9_1_1248 12 41 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 41 279
  (Polychromatic418967fa.accept_19_11_3_13_1_9178 11 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 41 279 (accept_3_4 10 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  41 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 9 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 41 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 41 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 41 279 (accept_3_4 7 41 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 41 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 41 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 41 279
  (Polychromatic418967fa.accept_10_5_1_9_1_791 5 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 41 279 (accept_3_4 4 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 41
  279 (Polychromatic418967fa.accept_16_3_9_7_1_6842 3 41 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 41 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 41 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 41 279 (accept_3_4 1 41 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 41 279))))))))))))))))))))))))))))))))))))))))) (allB_succ 40 279 (allA_succ_of_accept
  39 40 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 39 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 40 279 (accept_3_5 38 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 40 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 40 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 40 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 36 40 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 40 279 (accept_3_5 35 40 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 40 279 (Polychromatic418967fa.accept_13_8_1_6_1_997
  34 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 40 279
  (Polychromatic418967fa.accept_13_7_1_6_1_3287 33 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 40 279 (accept_3_5 32 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  40 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 40 279 (Polychromatic418967fa.accept_11_8_7_4_1_3011 30 40 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 40 279 (accept_3_5 29 40 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 40 279 (Polychromatic418967fa.accept_13_2_1_6_1_2365 28 40 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 40 279
  (Polychromatic418967fa.accept_15_12_10_9_1_798 27 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 40 279 (accept_3_5 26 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  40 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 40 279 (Polychromatic418967fa.accept_21_3_19_6_1_5081 24 40 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 40 279 (accept_3_5 23 40 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 40 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 22 40 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 40 279
  (Polychromatic418967fa.accept_13_8_1_6_1_997 21 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 40 279 (accept_3_5 20 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  40 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 40 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 18 40 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 40 279 (accept_3_5 17 40 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 40 279 (Polychromatic418967fa.accept_13_3_1_6_1_509 16 40 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 40 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 15 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 40 279 (accept_3_5 14 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  40 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 40 279 (Polychromatic418967fa.accept_15_12_10_9_1_798 12 40 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 40 279 (accept_3_5 11 40 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 40 279 (Polychromatic418967fa.accept_19_10_2_13_1_9183 10 40
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 40 279
  (Polychromatic418967fa.accept_13_9_1_6_1_510 9 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 40 279 (accept_3_5 8 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 40
  279 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 40 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 40 279 (Polychromatic418967fa.accept_12_6_4_3_1_361 6 40 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 40 279 (accept_3_5 5 40 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 40 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 4 40 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 40 279 (Polychromatic418967fa.accept_11_3_7_4_1_1133 3
  40 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 40 279 (accept_3_5 2 40 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 40 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 40
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 40
  279)))))))))))))))))))))))))))))))))))))))) (allB_succ 39 279 (allA_succ_of_accept 38 39 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 38 39 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 39 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 37 39 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 39 279 3 12 13 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 39 279 (Polychromatic418967fa.accept_11_2_6_4_1_3028
  35 39 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 39 279
  (Polychromatic418967fa.accept_21_13_18_6_1_6676 34 39 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 39 279 3 11 13 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 39 279 (Polychromatic418967fa.accept_17_15_5_7_1_2694 32 39 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 39 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 31 39 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 39 279 3 10 13 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 39 279
  (Polychromatic418967fa.accept_17_12_5_7_1_6179 29 39 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 39 279 (Polychromatic418967fa.accept_17_11_5_7_1_6177 28 39 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 39 279 3 9 13 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 39 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 26 39 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 39 279
  (Polychromatic418967fa.accept_18_7_3_9_1_1020 25 39 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 39 279 3 8 13 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 39 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 23 39 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 39 279 (Polychromatic418967fa.accept_27_22_12_9_1_17082 22 39
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 39 279 3 7 13 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 39 279
  (Polychromatic418967fa.accept_18_2_3_9_1_1996 20 39 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 39 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 19 39 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 39 279 3 6 13 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 39 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 17 39 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 39 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 16 39 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 39 279 3 5 13 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 39 279 (Polychromatic418967fa.accept_18_14_3_9_1_4234 14 39 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 39 279 (Polychromatic418967fa.accept_11_2_6_4_1_3028 13 39 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 39 279 3 4 13 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 39 279
  (Polychromatic418967fa.accept_17_11_5_7_1_6177 11 39 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 39 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 10 39 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 39 279 3 3 13 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 39 279 (Polychromatic418967fa.accept_18_8_3_9_1_4232 8 39 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 39 279
  (Polychromatic418967fa.accept_18_7_3_9_1_1020 7 39 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 39 279 3 2 13 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 39 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 5 39 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 39 279 (Polychromatic418967fa.accept_21_4_18_6_1_12825 4 39 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 39 279 3 1 13 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 39 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 2 39 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 39 279 (Polychromatic418967fa.accept_18_1_3_9_1_328 1 39 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 39 279))))))))))))))))))))))))))))))))))))))) (allB_succ 38 279
  (allA_succ_of_accept 37 38 279 (accept_3_4 37 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  38 279 (Polychromatic418967fa.accept_13_10_12_6_1_991 36 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 38 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 38 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 38 279 (accept_3_4 34 38 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 38 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 38 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 38 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 32 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 38 279 (accept_3_4 31 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  38 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 30 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 38 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 38 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 38 279 (accept_3_4 28 38 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 38 279 (Polychromatic418967fa.accept_10_7_8_9_1_785 27 38 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 38 279
  (Polychromatic418967fa.accept_22_4_16_15_1_3007 26 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 38 279 (accept_3_4 25 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  38 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 24 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 38 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 38 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 38 279 (accept_3_4 22 38 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 38 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 38 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 38 279
  (Polychromatic418967fa.accept_13_7_12_6_1_1039 20 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 38 279 (accept_3_4 19 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  38 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 18 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 38 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 38 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 38 279 (accept_3_4 16 38 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 38 279 (Polychromatic418967fa.accept_13_2_12_6_1_2394 15 38 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 38 279
  (Polychromatic418967fa.accept_10_4_8_9_1_784 14 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 38 279 (accept_3_4 13 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  38 279 (Polychromatic418967fa.accept_17_12_4_7_1_6257 12 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 38 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 38 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 38 279 (accept_3_4 10 38 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 38 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 38 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 38 279
  (Polychromatic418967fa.accept_17_8_4_7_1_7442 8 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 38 279 (accept_3_4 7 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 38
  279 (Polychromatic418967fa.accept_12_6_2_3_1_354 6 38 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 38 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 38 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 38 279 (accept_3_4 4 38 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 38 279 (Polychromatic418967fa.accept_14_3_10_13_1_339 3 38 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 38 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 2 38
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 38 279 (accept_3_4 1 38 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 38 279)))))))))))))))))))))))))))))))))))))) (allB_succ 37 279
  (allA_succ_of_accept 36 37 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 36 37 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 37 279 (accept_3_5 35 37 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 37 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 37 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 37 279 (Polychromatic418967fa.accept_12_9_1_3_1_350
  33 37 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 37 279 (accept_3_5 32
  37 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 37 279
  (Polychromatic418967fa.accept_7_3_2_6_1_56 31 37 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 37 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 37 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 37 279 (accept_3_5 29 37 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 37 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 37 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 37 279 (Polychromatic418967fa.accept_16_11_5_7_1_2395
  27 37 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 37 279 (accept_3_5 26
  37 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 37 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 25 37 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 37 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 24 37 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 37 279 (accept_3_5 23 37 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 37 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 37 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 37 279 (Polychromatic418967fa.accept_12_9_1_3_1_350
  21 37 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 37 279 (accept_3_5 20
  37 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 37 279
  (Polychromatic418967fa.accept_25_19_12_4_1_17081 19 37 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 37 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 37 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 37 279 (accept_3_5 17 37 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 37 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 37 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 37 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 15 37 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 37 279 (accept_3_5 14 37 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  37 279 (Polychromatic418967fa.accept_15_13_7_9_1_3210 13 37 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 37 279 (Polychromatic418967fa.accept_10_2_7_9_1_783 12 37 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 37 279 (accept_3_5 11 37 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 37 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 37 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 37 279
  (Polychromatic418967fa.accept_12_9_1_3_1_350 9 37 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 37 279 (accept_3_5 8 37 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 37
  279 (Polychromatic418967fa.accept_20_7_17_19_1_4229 7 37 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 37 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 37 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 37 279 (accept_3_5 5 37 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 37 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 37 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 37 279
  (Polychromatic418967fa.accept_7_3_2_6_1_56 3 37 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 37 279 (accept_3_5 2 37 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 37
  279 (Polychromatic418967fa.accept_7_1_2_6_1_55 1 37 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 37 279))))))))))))))))))))))))))))))))))))) (allB_succ 36 279 (allA_succ_of_accept 35 36 279
  (Polychromatic418967fa.accept_8_3_4_7_1_475 35 36 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 36 279 (Polychromatic418967fa.accept_15_4_6_9_1_2269 34 36 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 36 279 3 11 12 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 36 279 (Polychromatic418967fa.accept_17_15_2_7_1_7389
  32 36 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 36 279
  (Polychromatic418967fa.accept_13_5_10_6_1_2361 31 36 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 36 279 3 10 12 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 36 279 (Polychromatic418967fa.accept_11_7_3_4_1_729 29 36 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 36 279 (Polychromatic418967fa.accept_13_2_10_6_1_1676 28 36
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 36 279 9 3 4 31 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 36 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 26 36 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 36 279 (Polychromatic418967fa.accept_10_5_6_9_1_2235 25 36 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 36 279 3 8 12 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 36 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 23 36 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 36 279
  (Polychromatic418967fa.accept_13_9_10_6_1_1028 22 36 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 36 279 3 7 12 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 36 279 (Polychromatic418967fa.accept_21_20_15_6_1_11282 20 36 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 36 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 19 36 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 36 279 9 2 4 31 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 36 279
  (Polychromatic418967fa.accept_13_4_10_6_1_989 17 36 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 36 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 16 36 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 36 279 3 5 12 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 36 279 (Polychromatic418967fa.accept_15_14_6_9_1_2274 14 36 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 36 279
  (Polychromatic418967fa.accept_10_3_6_9_1_779 13 36 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 36 279 3 4 12 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 36 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 11 36 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 36 279 (Polychromatic418967fa.accept_20_10_16_19_1_5674 10 36
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 36 279 9 1 4 31 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 36 279
  (Polychromatic418967fa.accept_16_8_4_7_1_3390 8 36 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 36 279 (Polychromatic418967fa.accept_11_7_3_4_1_729 7 36 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 36 279 3 2 12 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 36 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 5 36 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 36 279
  (Polychromatic418967fa.accept_13_4_10_6_1_989 4 36 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 36 279 3 1 12 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 36 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 2 36 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 36 279 (Polychromatic418967fa.accept_15_1_6_9_1_254 1 36 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 36 279))))))))))))))))))))))))))))))))))))
  (allB_succ 35 279 (allA_succ_of_accept 34 35 279 (accept_3_4 34 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 35 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 33 35 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 35 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 35 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 35 279 (accept_3_4 31 35 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 35 279 (Polychromatic418967fa.accept_13_4_9_6_1_2376
  30 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 35 279
  (Polychromatic418967fa.accept_13_3_9_6_1_502 29 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 35 279 (accept_3_4 28 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  35 279 (Polychromatic418967fa.accept_13_1_9_6_1_146 27 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 35 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 35 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 35 279 (accept_3_4 25 35 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 35 279 (Polychromatic418967fa.accept_10_4_5_9_1_1231 24 35 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 35 279
  (Polychromatic418967fa.accept_13_10_9_6_1_1026 23 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 35 279 (accept_3_4 22 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  35 279 (Polychromatic418967fa.accept_10_1_5_9_1_157 21 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 35 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 35 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 35 279 (accept_3_4 19 35 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 35 279 (Polychromatic418967fa.accept_15_3_5_9_1_764 18 35 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 35 279
  (Polychromatic418967fa.accept_11_6_2_4_1_1703 17 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 35 279 (accept_3_4 16 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  35 279 (Polychromatic418967fa.accept_13_2_9_6_1_501 15 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 35 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 35 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 35 279 (accept_3_4 13 35 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 35 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 12 35 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 35 279
  (Polychromatic418967fa.accept_10_1_5_9_1_157 11 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 35 279 (accept_3_4 10 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  35 279 (Polychromatic418967fa.accept_11_9_2_4_1_707 9 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 35 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 35 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 35 279 (accept_3_4 7 35 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 35 279 (Polychromatic418967fa.accept_10_6_5_9_1_1233 6 35 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 35 279
  (Polychromatic418967fa.accept_20_5_15_19_1_4225 5 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 35 279 (accept_3_4 4 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 35
  279 (Polychromatic418967fa.accept_13_3_9_6_1_502 3 35 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 35 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 35 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 35 279 (accept_3_4 1 35 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 35 279))))))))))))))))))))))))))))))))))) (allB_succ 34 279 (allA_succ_of_accept 33 34 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 33 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 34 279 (accept_3_5 32 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  34 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 34 279 (Polychromatic418967fa.accept_11_8_1_4_1_2318 30 34 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 34 279 (accept_3_5 29 34 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 34 279 (Polychromatic418967fa.accept_10_8_4_9_1_1229 28 34 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 34 279
  (Polychromatic418967fa.accept_13_1_8_6_1_1016 27 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 34 279 (accept_3_5 26 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  34 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 34 279 (Polychromatic418967fa.accept_13_11_8_6_1_1023 24 34 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 34 279 (accept_3_5 23 34 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 34 279 (Polychromatic418967fa.accept_23_22_11_3_1_10778 22 34
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 34 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 34 279 (accept_3_5 20 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  34 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 34 279 (Polychromatic418967fa.accept_10_8_4_9_1_1229 18 34 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 34 279 (accept_3_5 17 34 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 34 279 (Polychromatic418967fa.accept_19_16_15_13_1_1335 16 34 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 34 279
  (Polychromatic418967fa.accept_10_5_4_9_1_420 15 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 34 279 (accept_3_5 14 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  34 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 34 279 (Polychromatic418967fa.accept_14_12_6_13_1_3173 12 34 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 34 279 (accept_3_5 11 34 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 34 279 (Polychromatic418967fa.accept_15_10_4_9_1_3203 10 34
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 34 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 34 279 (accept_3_5 8 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 34
  279 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 34 279 (Polychromatic418967fa.accept_12_6_10_3_1_1313 6 34 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 34 279 (accept_3_5 5 34 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 34 279 (Polychromatic418967fa.accept_19_4_15_13_1_13215 4 34 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 34 279
  (Polychromatic418967fa.accept_10_3_4_9_1_15 3 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 34 279 (accept_3_5 2 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 34
  279 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 34 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 34 279)))))))))))))))))))))))))))))))))) (allB_succ 33 279 (allA_succ_of_accept 32 33 279
  (Polychromatic418967fa.accept_7_4_5_6_1_344 32 33 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 33 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 31 33 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 33 279 3 10 11 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 33 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 29
  33 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 33 279
  (Polychromatic418967fa.accept_15_13_3_9_1_1482 28 33 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 33 279 3 9 11 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 33 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 33 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 33 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 25 33 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 33 279 3 8 11 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 33 279
  (Polychromatic418967fa.accept_12_11_9_3_1_792 23 33 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 33 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 33 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 33 279 3 7 11 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 33 279 (Polychromatic418967fa.accept_14_6_5_13_1_367 20 33 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 33 279
  (Polychromatic418967fa.accept_12_7_9_3_1_767 19 33 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 33 279 3 6 11 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 33 279 (Polychromatic418967fa.accept_12_5_9_3_1_85 17 33 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 33 279 (Polychromatic418967fa.accept_10_6_3_9_1_1207 16 33 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 33 279 3 5 11 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 33 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 14 33 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 33 279 (Polychromatic418967fa.accept_12_1_9_3_1_370 13 33 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 33 279 3 4 11 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 33 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 11 33 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 33 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 10 33 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 33 279 3 3 11 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 33 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 8 33 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 33 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 7 33 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 33 279 3 2 11 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 33 279
  (Polychromatic418967fa.accept_12_5_9_3_1_85 5 33 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 33 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 4 33 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 33 279 3 1 11 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 33 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 33 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 33 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 1 33 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 33 279))))))))))))))))))))))))))))))))) (allB_succ 32 279 (allA_succ_of_accept 31 32 279 (accept_3_4 31 32
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 32 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 30 32 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 32 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 32 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 32 279 (accept_3_4 28 32 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 32 279 (Polychromatic418967fa.accept_10_7_2_9_1_775 27 32 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 32 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 26
  32 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 32 279 (accept_3_4 25 32
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 32 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 24 32 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 32 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 32 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 32 279 (accept_3_4 22 32 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 32 279 (Polychromatic418967fa.accept_10_1_2_9_1_152 21 32 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 32 279
  (Polychromatic418967fa.accept_21_20_11_6_1_8306 20 32 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 32 279 (accept_3_4 19 32 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  32 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 18 32 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 32 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 32 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 32 279 (accept_3_4 16 32 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 32 279 (Polychromatic418967fa.accept_21_15_11_6_1_5121 15 32 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 32 279
  (Polychromatic418967fa.accept_21_14_11_6_1_8305 14 32 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 32 279 (accept_3_4 13 32 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  32 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 12 32 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 32 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 32 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 32 279 (accept_3_4 10 32 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 32 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 9 32 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 32 279
  (Polychromatic418967fa.accept_15_8_2_9_1_3200 8 32 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 32 279 (accept_3_4 7 32 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 32
  279 (Polychromatic418967fa.accept_12_6_8_3_1_82 6 32 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 32 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 32 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 32 279 (accept_3_4 4 32 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 32 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 3 32 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 32 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 2
  32 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 32 279 (accept_3_4 1 32 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 32 279)))))))))))))))))))))))))))))))) (allB_succ 31 279
  (allA_succ_of_accept 30 31 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 30 31 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 31 279 (accept_3_5 29 31 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 31 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 31 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 31 279 (Polychromatic418967fa.accept_13_1_5_6_1_1048
  27 31 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 31 279 (accept_3_5 26
  31 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 31 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 25 31 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 31 279 (Polychromatic418967fa.accept_11_2_9_4_1_310 24 31 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 31 279 (accept_3_5 23 31 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 31 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 31 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 31 279 (Polychromatic418967fa.accept_12_9_7_3_1_1309
  21 31 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 31 279 (accept_3_5 20
  31 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 31 279
  (Polychromatic418967fa.accept_16_3_15_7_1_3417 19 31 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 31 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 18 31 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 31 279 (accept_3_5 17 31 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 31 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 31 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 31 279 (Polychromatic418967fa.accept_10_5_1_9_1_791
  15 31 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 31 279 (accept_3_5 14
  31 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 31 279
  (Polychromatic418967fa.accept_11_2_9_4_1_310 13 31 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 31 279 (Polychromatic418967fa.accept_10_2_1_9_1_1248 12 31 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 31 279 (accept_3_5 11 31 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 31 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 31 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 31 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 9 31
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 31 279 (accept_3_5 8 31 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 31 279 (Polychromatic418967fa.accept_15_7_1_9_1_1500 7
  31 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 31 279
  (Polychromatic418967fa.accept_15_6_1_9_1_1476 6 31 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 31 279 (accept_3_5 5 31 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 31
  279 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 31 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 31 279 (Polychromatic418967fa.accept_13_3_5_6_1_3192 3 31 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 31 279 (accept_3_5 2 31 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 31 279 (Polychromatic418967fa.accept_13_1_5_6_1_1048 1 31 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 31 279))))))))))))))))))))))))))))))) (allB_succ 30 279
  (allA_succ_of_accept 29 30 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 30 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 30 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 28 30 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 30 279 3 9 10 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 30 279
  (Polychromatic418967fa.accept_12_2_6_3_1_331 26 30 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 30 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 30 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 30 279 3 8 10 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 30 279 (Polychromatic418967fa.accept_11_1_8_4_1_717 23 30 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 30 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 22 30 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 30 279 3 7 10 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 30 279 (Polychromatic418967fa.accept_12_8_6_3_1_366 20 30 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 30 279 (Polychromatic418967fa.accept_17_2_13_7_1_5011 19 30
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 30 279 3 6 10 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 30 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 17 30 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 30 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 16 30 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 30 279 3 5 10 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 30 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 14 30 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 30 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 13 30 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 30 279 3 4 10 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 30 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 11 30 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 30 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 10 30 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 30 279 3 3 10 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 30 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 8 30 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 30 279 (Polychromatic418967fa.accept_11_7_8_4_1_718 7 30 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 30 279 3 2 10 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 30 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 30 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 30 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 4 30 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 30 279 3 1 10 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 30 279 (Polychromatic418967fa.accept_12_2_6_3_1_331 2 30 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 30 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 30 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 30 279)))))))))))))))))))))))))))))) (allB_succ
  29 279 (allA_succ_of_accept 28 29 279 (accept_3_4 28 29 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 29 279 (Polychromatic418967fa.accept_13_1_3_6_1_158 27 29 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 29 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 29 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 29 279 (accept_3_4 25 29 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 29 279
  (Polychromatic418967fa.accept_19_5_10_13_1_4883 24 29 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 29 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 23 29 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 29 279 (accept_3_4 22 29 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 29 279 (Polychromatic418967fa.accept_12_9_5_3_1_782 21 29 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 29 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 20
  29 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 29 279 (accept_3_4 19 29
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 29 279 (Polychromatic418967fa.accept_4_2_1_3_1_27
  18 29 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 29 279
  (Polychromatic418967fa.accept_27_17_2_9_1_5565 17 29 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 29 279 (accept_3_4 16 29 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  29 279 (Polychromatic418967fa.accept_18_15_11_9_1_4256 15 29 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 29 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 29 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 29 279 (accept_3_4 13 29 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 29 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 12 29 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 29 279
  (Polychromatic418967fa.accept_22_11_7_15_1_14114 11 29 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 29 279 (accept_3_4 10 29 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 29 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 9 29 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 29 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 29 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 29 279 (accept_3_4 7 29 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 29 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 29
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 29 279
  (Polychromatic418967fa.accept_7_5_1_6_1_163 5 29 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 29 279 (accept_3_4 4 29 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 29
  279 (Polychromatic418967fa.accept_11_3_7_4_1_1133 3 29 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 29 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 29 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 29 279 (accept_3_4 1 29 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 29 279))))))))))))))))))))))))))))) (allB_succ 28 279 (allA_succ_of_accept 27 28 279
  (Polychromatic418967fa.accept_8_3_4_7_1_475 27 28 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 28 279 (accept_3_5 26 28 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  28 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 28 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 28 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 24 28 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 28 279 (accept_3_5 23 28 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 28 279 (Polychromatic418967fa.accept_13_9_2_6_1_514 22 28 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 28 279
  (Polychromatic418967fa.accept_10_1_8_9_1_787 21 28 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 28 279 (accept_3_5 20 28 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  28 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 28 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 28 279 (Polychromatic418967fa.accept_12_6_4_3_1_361 18 28 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 28 279 (accept_3_5 17 28 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 28 279 (Polychromatic418967fa.accept_21_16_7_6_1_6687 16 28 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 28 279
  (Polychromatic418967fa.accept_18_15_10_9_1_2009 15 28 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 28 279 (accept_3_5 14 28 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  28 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 28 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 28 279 (Polychromatic418967fa.accept_13_12_2_6_1_2396 12 28 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 28 279 (accept_3_5 11 28 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 28 279 (Polychromatic418967fa.accept_13_10_2_6_1_1044 10 28
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 28 279
  (Polychromatic418967fa.accept_13_9_2_6_1_514 9 28 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 28 279 (accept_3_5 8 28 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 28
  279 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 28 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 28 279 (Polychromatic418967fa.accept_12_6_4_3_1_361 6 28 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 28 279 (accept_3_5 5 28 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 28 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 4 28 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 28 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 3
  28 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 28 279 (accept_3_5 2 28 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 28 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 28
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 28 279))))))))))))))))))))))))))))
  (allB_succ 27 279 (allA_succ_of_accept 26 27 279 (Polychromatic418967fa.accept_20_6_7_19_1_7185 26 27 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 27 279
  (Polychromatic418967fa.accept_15_10_12_9_1_776 25 27 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 27 279 3 8 9 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 27 279 (Polychromatic418967fa.accept_19_4_8_13_1_7802 23 27 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 27 279 (Polychromatic418967fa.accept_10_2_7_9_1_783 22 27 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 27 279 3 7 9 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 27 279
  (Polychromatic418967fa.accept_8_4_3_7_1_491 20 27 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 27 279 (Polychromatic418967fa.accept_15_4_12_9_1_773 19 27 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 27 279 9 2 3 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 27 279 (Polychromatic418967fa.accept_20_17_7_19_1_13006 17 27
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 27 279
  (Polychromatic418967fa.accept_13_3_1_6_1_509 16 27 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 27 279 3 5 9 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 27 279 (Polychromatic418967fa.accept_15_14_12_9_1_3216 14 27 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 27 279 (Polychromatic418967fa.accept_23_13_4_3_1_13913 13 27
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 27 279 3 4 9 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 27 279
  (Polychromatic418967fa.accept_22_11_5_15_1_7826 11 27 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 27 279 (Polychromatic418967fa.accept_11_10_5_4_1_711 10 27 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 27 279 9 1 3 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 27 279 (Polychromatic418967fa.accept_10_8_7_9_1_425 8 27 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 27 279
  (Polychromatic418967fa.accept_13_7_1_6_1_3287 7 27 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 27 279 3 2 9 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 27 279 (Polychromatic418967fa.accept_13_5_1_6_1_2367 5 27 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 27 279 (Polychromatic418967fa.accept_8_4_3_7_1_491 4 27 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 27 279 3 1 9 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 27 279
  (Polychromatic418967fa.accept_10_2_7_9_1_783 2 27 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 27 279 (Polychromatic418967fa.accept_17_1_10_7_1_12461 1 27 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 27 279))))))))))))))))))))))))))) (allB_succ 26 279 (allA_succ_of_accept 25
  26 279 (accept_3_4 25 26 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 26 279
  (Polychromatic418967fa.accept_18_6_8_9_1_1960 24 26 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 26 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 26 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 26 279 (accept_3_4 22 26 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 26 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 26 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 26 279
  (Polychromatic418967fa.accept_14_6_12_13_1_3180 20 26 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 26 279 (accept_3_4 19 26 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  26 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 18 26 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 26 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 26 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 26 279 (accept_3_4 16 26 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 26 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 15 26 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 26 279
  (Polychromatic418967fa.accept_16_14_10_7_1_2363 14 26 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 26 279 (accept_3_4 13 26 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  26 279 (Polychromatic418967fa.accept_21_12_5_6_1_14177 12 26 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 26 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 26 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 26 279 (accept_3_4 10 26 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 26 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 26 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 26 279
  (Polychromatic418967fa.accept_7_1_5_6_1_59 8 26 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 26 279 (accept_3_4 7 26 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 26
  279 (Polychromatic418967fa.accept_12_6_2_3_1_354 6 26 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 26 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 26 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 26 279 (accept_3_4 4 26 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 26 279 (Polychromatic418967fa.accept_10_3_6_9_1_779 3 26 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 26 279 (Polychromatic418967fa.accept_15_2_11_9_1_263 2
  26 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 26 279 (accept_3_4 1 26 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 26 279)))))))))))))))))))))))))) (allB_succ 25 279
  (allA_succ_of_accept 24 25 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 24 25 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 25 279 (accept_3_5 23 25 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 25 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 25 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 25 279 (Polychromatic418967fa.accept_10_1_5_9_1_157
  21 25 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 25 279 (accept_3_5 20
  25 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 25 279
  (Polychromatic418967fa.accept_7_5_4_6_1_167 19 25 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 25 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 25 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 25 279 (accept_3_5 17 25 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 25 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 25 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 25 279 (Polychromatic418967fa.accept_13_2_12_6_1_2394
  15 25 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 25 279 (accept_3_5 14
  25 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 25 279
  (Polychromatic418967fa.accept_16_13_9_7_1_4532 13 25 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 25 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 12 25 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 25 279 (accept_3_5 11 25 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 25 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 25 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 25 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 9
  25 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 25 279 (accept_3_5 8 25 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 25 279 (Polychromatic418967fa.accept_11_7_3_4_1_729 7
  25 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 25 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 25 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 25 279 (accept_3_5 5 25 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 25
  279 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 25 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 25 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 3 25 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 25 279 (accept_3_5 2 25 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 25 279 (Polychromatic418967fa.accept_10_1_5_9_1_157 1 25 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 25 279))))))))))))))))))))))))) (allB_succ 24 279
  (allA_succ_of_accept 23 24 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 23 24 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 24 279 (Polychromatic418967fa.accept_20_2_4_19_1_5634 22 24
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 24 279 3 7 8 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 24 279
  (Polychromatic418967fa.accept_11_9_2_4_1_707 20 24 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 24 279 (Polychromatic418967fa.accept_18_1_6_9_1_2001 19 24 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 24 279 3 6 8 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 24 279 (Polychromatic418967fa.accept_11_6_2_4_1_1703 17 24 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 24 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 16 24 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 24 279 3 5 8 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 24 279 (Polychromatic418967fa.accept_18_14_6_9_1_1950 14 24 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 24 279 (Polychromatic418967fa.accept_10_3_4_9_1_15 13 24 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 24 279 3 4 8 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 24 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 11 24 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 24 279 (Polychromatic418967fa.accept_19_10_5_13_1_6287 10 24 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 24 279 3 3 8 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 24 279 (Polychromatic418967fa.accept_10_8_4_9_1_1229 8 24 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 24 279
  (Polychromatic418967fa.accept_18_7_6_9_1_4205 7 24 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 24 279 3 2 8 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 24 279 (Polychromatic418967fa.accept_10_5_4_9_1_420 5 24 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 24 279 (Polychromatic418967fa.accept_7_4_3_6_1_340 4 24 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 24 279 3 1 8 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 24 279
  (Polychromatic418967fa.accept_7_2_3_6_1_4 2 24 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 24 279 (Polychromatic418967fa.accept_16_1_8_7_1_3377 1 24 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 24 279)))))))))))))))))))))))) (allB_succ 23 279 (allA_succ_of_accept 22 23
  279 (accept_3_4 22 23 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 23 279
  (Polychromatic418967fa.accept_12_9_11_3_1_772 21 23 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 23 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 23 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 23 279 (accept_3_4 19 23 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 23 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 18 23 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 23 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 17
  23 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 23 279 (accept_3_4 16 23
  279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 23 279 (Polychromatic418967fa.accept_7_1_2_6_1_55
  15 23 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 23 279
  (Polychromatic418967fa.accept_6_2_5_3_1_16 14 23 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 23 279 (accept_3_4 13 23 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  23 279 (Polychromatic418967fa.accept_13_12_10_6_1_3212 12 23 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 23 279 (Polychromatic418967fa.accept_7_4_2_6_1_337 11 23 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 23 279 (accept_3_4 10 23 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 23 279 (Polychromatic418967fa.accept_12_9_11_3_1_772 9 23 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 23 279
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 23 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 23 279 (accept_3_4 7 23 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 23
  279 (Polychromatic418967fa.accept_10_6_3_9_1_1207 6 23 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 23 279 (Polychromatic418967fa.accept_13_5_10_6_1_2361 5 23 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 23 279 (accept_3_4 4 23 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 23 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 3 23 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 23 279
  (Polychromatic418967fa.accept_6_2_5_3_1_16 2 23 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 23 279 (accept_3_4 1 23 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 23
  279))))))))))))))))))))))) (allB_succ 22 279 (allA_succ_of_accept 21 22 279 (Polychromatic418967fa.accept_4_1_2_3_1_9
  21 22 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 22 279 (accept_3_5 20
  22 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 22 279
  (Polychromatic418967fa.accept_6_1_4_3_1_14 19 22 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 22 279 (Polychromatic418967fa.accept_12_6_10_3_1_1313 18 22 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 22 279 (accept_3_5 17 22 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 22 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 16 22 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 22 279 (Polychromatic418967fa.accept_13_2_9_6_1_501
  15 22 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 22 279 (accept_3_5 14
  22 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 22 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 13 22 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 22 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 12 22 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 22 279 (accept_3_5 11 22 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 22 279 (Polychromatic418967fa.accept_13_10_9_6_1_1026 10 22 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 22 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 22 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 22 279 (accept_3_5 8 22 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 22
  279 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 22 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 22 279 (Polychromatic418967fa.accept_12_6_10_3_1_1313 6 22 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 22 279 (accept_3_5 5 22 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 22 279 (Polychromatic418967fa.accept_13_4_9_6_1_2376 4 22 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 22 279 (Polychromatic418967fa.accept_13_3_9_6_1_502 3
  22 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 22 279 (accept_3_5 2 22 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 22 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 22
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 22 279)))))))))))))))))))))) (allB_succ 21
  279 (allA_succ_of_accept 20 21 279 (Polychromatic418967fa.accept_14_6_7_13_1_3158 20 21 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 21 279 (Polychromatic418967fa.accept_12_7_9_3_1_767
  19 21 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 21 279 3 6 7 93 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 21 279
  (Polychromatic418967fa.accept_12_5_9_3_1_85 17 21 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 21 279 (Polychromatic418967fa.accept_11_5_10_4_1_1157 16 21 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 21 279 3 5 7 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 21 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 21 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 21 279
  (Polychromatic418967fa.accept_12_1_9_3_1_370 13 21 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 21 279 3 4 7 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 21 279 (Polychromatic418967fa.accept_12_11_9_3_1_792 11 21 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 21 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 21 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 21 279 3 3 7 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 21 279
  (Polychromatic418967fa.accept_10_8_1_9_1_413 8 21 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 21 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 7 21 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 21 279 3 2 7 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 21 279 (Polychromatic418967fa.accept_10_5_1_9_1_791 5 21 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 21 279
  (Polychromatic418967fa.accept_15_4_6_9_1_2269 4 21 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 21 279 3 1 7 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 21 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 21 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 21 279 (Polychromatic418967fa.accept_12_1_9_3_1_370 1 21 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 21 279))))))))))))))))))))) (allB_succ 20 279
  (allA_succ_of_accept 19 20 279 (accept_3_4 19 20 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  20 279 (Polychromatic418967fa.accept_12_6_8_3_1_82 18 20 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 20 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 20 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 20 279 (accept_3_4 16 20 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 20 279 (Polychromatic418967fa.accept_21_15_20_6_1_6625 15 20 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 20 279
  (Polychromatic418967fa.accept_13_1_7_6_1_142 14 20 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 20 279 (accept_3_4 13 20 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  20 279 (Polychromatic418967fa.accept_13_12_7_6_1_1015 12 20 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 20 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 20 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 20 279 (accept_3_4 10 20 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 20 279 (Polychromatic418967fa.accept_13_9_7_6_1_1673 9 20 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 20 279
  (Polychromatic418967fa.accept_16_8_4_7_1_3390 8 20 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 20 279 (accept_3_4 7 20 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 20
  279 (Polychromatic418967fa.accept_12_6_8_3_1_82 6 20 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 20 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 20 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 20 279 (accept_3_4 4 20 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 20 279 (Polychromatic418967fa.accept_8_3_4_7_1_475 3 20 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 20 279 (Polychromatic418967fa.accept_11_2_9_4_1_310 2
  20 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 20 279 (accept_3_4 1 20 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 20 279)))))))))))))))))))) (allB_succ 19 279 (allA_succ_of_accept
  18 19 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 18 19 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 19 279 (accept_3_5 17 19 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 19 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 19 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 19 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 15 19 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 19 279 (accept_3_5 14 19 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 19 279 (Polychromatic418967fa.accept_15_13_4_9_1_2283
  13 19 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 19 279
  (Polychromatic418967fa.accept_8_4_3_7_1_491 12 19 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 19 279 (accept_3_5 11 19 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  19 279 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 19 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 19 279 (Polychromatic418967fa.accept_12_9_7_3_1_1309 9 19 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 19 279 (accept_3_5 8 19 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 19 279 (Polychromatic418967fa.accept_11_7_8_4_1_718 7 19 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 19 279
  (Polychromatic418967fa.accept_14_6_5_13_1_367 6 19 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 19 279 (accept_3_5 5 19 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 19
  279 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 19 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 19 279 (Polychromatic418967fa.accept_18_3_1_9_1_1929 3 19 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 19 279 (accept_3_5 2 19 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 19 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 1 19 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 19 279))))))))))))))))))) (allB_succ 18 279 (allA_succ_of_accept 17
  18 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 18 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 18 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 16 18 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 18 279 3 5 6 93 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 18 279 (Polychromatic418967fa.accept_10_4_8_9_1_784 14
  18 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 18 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 13 18 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 18 279 3 4 6 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 18 279 (Polychromatic418967fa.accept_10_1_8_9_1_787 11 18 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 18 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 10 18 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 18 279 9 1 2 31 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 18 279
  (Polychromatic418967fa.accept_11_8_7_4_1_3011 8 18 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 18 279 (Polychromatic418967fa.accept_10_7_8_9_1_785 7 18 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 18 279 3 2 6 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 18 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 18 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 18 279
  (Polychromatic418967fa.accept_10_4_8_9_1_784 4 18 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 18 279 3 1 6 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 18 279 (Polychromatic418967fa.accept_7_2_4_6_1_166 2 18 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 18 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 18 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 18 279)))))))))))))))))) (allB_succ 17 279
  (allA_succ_of_accept 16 17 279 (accept_3_4 16 17 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  17 279 (Polychromatic418967fa.accept_13_2_4_6_1_2356 15 17 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 17 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 17 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 17 279 (accept_3_4 13 17 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 17 279 (Polychromatic418967fa.accept_10_2_7_9_1_783 12 17 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 17 279
  (Polychromatic418967fa.accept_7_4_3_6_1_340 11 17 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 17 279 (accept_3_4 10 17 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  17 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 9 17 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 17 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 17 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 17 279 (accept_3_4 7 17 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 17 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 17 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 17 279 (Polychromatic418967fa.accept_13_5_4_6_1_2371 5
  17 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 17 279 (accept_3_4 4 17 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 17 279 (Polychromatic418967fa.accept_25_3_17_4_1_17080
  3 17 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 17 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 2 17 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 17 279 (accept_3_4 1 17 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 17
  279))))))))))))))))) (allB_succ 16 279 (allA_succ_of_accept 15 16 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 15 16
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 16 279 (accept_3_5 14 16 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 16 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 13
  16 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 16 279
  (Polychromatic418967fa.accept_18_12_16_9_1_4198 12 16 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 16 279 (accept_3_5 11 16 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  16 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 10 16 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 16 279 (Polychromatic418967fa.accept_13_9_3_6_1_1661 9 16 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 16 279 (accept_3_5 8 16 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 16 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 16 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 16 279
  (Polychromatic418967fa.accept_12_6_4_3_1_361 6 16 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 16 279 (accept_3_5 5 16 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 16
  279 (Polychromatic418967fa.accept_7_4_2_6_1_337 4 16 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 16 279 (Polychromatic418967fa.accept_7_3_2_6_1_56 3 16 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 16 279 (accept_3_5 2 16 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 16 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 16 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 16 279)))))))))))))))) (allB_succ 15 279 (allA_succ_of_accept 14 15
  279 (Polychromatic418967fa.accept_10_4_5_9_1_1231 14 15 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 15 279 (Polychromatic418967fa.accept_21_13_15_6_1_3556 13 15 279 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 15 279 3 4 5 93 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 15 279
  (Polychromatic418967fa.accept_10_1_5_9_1_157 11 15 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 15 279 (Polychromatic418967fa.accept_13_10_2_6_1_1044 10 15 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 15 279 3 3 5 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 15 279 (Polychromatic418967fa.accept_13_8_2_6_1_2385 8 15 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 15 279
  (Polychromatic418967fa.accept_14_7_1_13_1_357 7 15 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 15 279 3 2 5 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 15 279 (Polychromatic418967fa.accept_7_5_1_6_1_163 5 15 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 15 279 (Polychromatic418967fa.accept_10_4_5_9_1_1231 4 15 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 15 279 3 1 5 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 15 279
  (Polychromatic418967fa.accept_7_2_1_6_1_173 2 15 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 15 279 (Polychromatic418967fa.accept_10_1_5_9_1_157 1 15 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 15 279))))))))))))))) (allB_succ 14 279 (allA_succ_of_accept 13 14 279
  (accept_3_4 13 14 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 14 279
  (Polychromatic418967fa.accept_15_12_14_9_1_778 12 14 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 14 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 14 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 14 279 (accept_3_4 10 14 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 14 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 14 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 14 279 (Polychromatic418967fa.accept_10_8_4_9_1_1229 8
  14 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 14 279 (accept_3_4 7 14 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 14 279 (Polychromatic418967fa.accept_12_6_2_3_1_354 6
  14 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 14 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 5 14 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 14 279 (accept_3_4 4 14 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 14
  279 (Polychromatic418967fa.accept_10_3_4_9_1_15 3 14 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 14 279 (Polychromatic418967fa.accept_13_2_1_6_1_2365 2 14 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 14 279 (accept_3_4 1 14 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 14 279)))))))))))))) (allB_succ 13 279 (allA_succ_of_accept 12 13 279
  (Polychromatic418967fa.accept_20_12_13_19_1_8690 12 13 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 13 279 (accept_3_5 11 13 279 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 13 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 13 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 13 279 (Polychromatic418967fa.accept_11_9_2_4_1_707 9 13 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 13 279 (accept_3_5 8 13 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 13 279 (Polychromatic418967fa.accept_15_7_13_9_1_1466
  7 13 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 13 279
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 13 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 13 279 (accept_3_5 5 13 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 13
  279 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 13 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 13 279 (Polychromatic418967fa.accept_15_3_13_9_1_3196 3 13 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 13 279 (accept_3_5 2 13 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 13 279 (Polychromatic418967fa.accept_23_1_13_3_1_17079 1 13 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 13 279))))))))))))) (allB_succ 12 279 (allA_succ_of_accept 11 12
  279 (Polychromatic418967fa.accept_7_4_5_6_1_344 11 12 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 12 279 (Polychromatic418967fa.accept_13_10_12_6_1_991 10 12 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 12 279 3 3 4 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 12 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 8 12 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 12 279
  (Polychromatic418967fa.accept_10_7_2_9_1_775 7 12 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 12 279 3 2 4 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 12 279 (Polychromatic418967fa.accept_13_5_12_6_1_508 5 12 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 12 279 (Polychromatic418967fa.accept_7_4_5_6_1_344 4 12 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 12 279 3 1 4 93 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 12 279
  (Polychromatic418967fa.accept_13_2_12_6_1_2394 2 12 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 12 279 (Polychromatic418967fa.accept_7_1_5_6_1_59 1 12 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 12 279)))))))))))) (allB_succ 11 279 (allA_succ_of_accept 10 11 279
  (accept_3_4 10 11 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 11 279
  (Polychromatic418967fa.accept_7_2_4_6_1_166 9 11 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 11 279 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 11 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 11 279 (accept_3_4 7 11 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 11 279 (Polychromatic418967fa.accept_15_6_11_9_1_3215 6 11 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 11 279 (Polychromatic418967fa.accept_7_5_4_6_1_167 5
  11 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 11 279 (accept_3_4 4 11 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 11 279 (Polychromatic418967fa.accept_7_3_4_6_1_329 3
  11 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 11 279
  (Polychromatic418967fa.accept_6_2_5_3_1_16 2 11 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 11 279 (accept_3_4 1 11 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 11
  279))))))))))) (allB_succ 10 279 (allA_succ_of_accept 9 10 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 10 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 10 279 (accept_3_5 8 10 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 10 279 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 10
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 10 279
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 6 10 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 10 279 (accept_3_5 5 10 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 10
  279 (Polychromatic418967fa.accept_7_4_3_6_1_340 4 10 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 10 279 (Polychromatic418967fa.accept_13_3_10_6_1_2382 3 10 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 10 279 (accept_3_5 2 10 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 10 279 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 10 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 10 279)))))))))) (allB_succ 9 279 (allA_succ_of_accept 8 9 279
  (Polychromatic418967fa.accept_7_1_2_6_1_55 8 9 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 9 279 (Polychromatic418967fa.accept_12_7_9_3_1_767 7 9 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 9 279 3 2 3 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 9 279 (Polychromatic418967fa.accept_12_5_9_3_1_85 5 9 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 9 279
  (Polychromatic418967fa.accept_7_4_2_6_1_337 4 9 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 9 279 3 1 3 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 9 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 9 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 9 279 (Polychromatic418967fa.accept_7_1_2_6_1_55 1 9 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 9 279))))))))) (allB_succ 8 279
  (allA_succ_of_accept 7 8 279 (accept_3_4 7 8 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 8 279
  (Polychromatic418967fa.accept_12_6_8_3_1_82 6 8 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 8 279 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 8 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 8 279 (accept_3_4 4 8 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 8 279 (Polychromatic418967fa.accept_15_3_8_9_1_795 3 8 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 8 279 (Polychromatic418967fa.accept_7_2_1_6_1_173 2 8
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 8 279 (accept_3_4 1 8 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 8 279)))))))) (allB_succ 7 279 (allA_succ_of_accept 6 7 279
  (Polychromatic418967fa.accept_14_6_7_13_1_3158 6 7 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 7 279 (accept_3_5 5 7 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 7 279
  (Polychromatic418967fa.accept_6_4_1_3_1_77 4 7 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 7 279 (Polychromatic418967fa.accept_11_3_7_4_1_1133 3 7 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 7 279 (accept_3_5 2 7 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 7 279 (Polychromatic418967fa.accept_13_1_7_6_1_142 1 7 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 7 279))))))) (allB_succ 6 279 (allA_succ_of_accept 5 6 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 5 6 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 6 279 (Polychromatic418967fa.accept_12_4_6_3_1_332 4 6 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 6 279 3 1 2 93 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 6 279 (Polychromatic418967fa.accept_11_2_6_4_1_3028 2 6 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 6 279
  (Polychromatic418967fa.accept_4_1_2_3_1_9 1 6 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 6 279)))))) (allB_succ 5 279 (allA_succ_of_accept 4 5 279 (accept_3_4 4 5 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 5 279 (Polychromatic418967fa.accept_13_3_5_6_1_3192 3 5 279 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 5 279 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 5
  279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 5 279 (accept_3_4 1 5 279
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 5 279))))) (allB_succ 4 279 (allA_succ_of_accept 3 4 279
  (Polychromatic418967fa.accept_7_3_4_6_1_329 3 4 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 4 279 (accept_3_5 2 4 279 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 4 279
  (Polychromatic418967fa.accept_6_1_4_3_1_14 1 4 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 4 279)))) (allB_succ 3 279 (allA_succ_of_accept 2 3 279 (Polychromatic418967fa.accept_7_2_3_6_1_4 2 3 279
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 3 279
  (Polychromatic418967fa.accept_13_1_3_6_1_158 1 3 279 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 3 279))) (allB_succ 2 279 (allA_succ_of_accept 1 2 279 (accept_3_4 1 2 279 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 2 279)) (allB_two
  279))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


