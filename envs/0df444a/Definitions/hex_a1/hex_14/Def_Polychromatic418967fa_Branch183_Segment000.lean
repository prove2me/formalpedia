-- Prove2me | Definitions.hex_a1.hex_14.Def_Polychromatic418967fa_Branch183_Segment000
-- name    : Polychromatic418967fa_Branch183_Segment000
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:27:19.224109+00:00
-- url     : https://prove2.me/theorems/a114766b-bdd3-4a62-987d-890866433622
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

def Polychromatic418967fa.branch_183_segment_000 : allB 101 183 :=
  allB_succ' 84 100 183 (Eq.refl Bool.true) (allA_succ_of_accept 83 100 183 (accept_3_5 83 100 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 100 183 (Polychromatic418967fa.accept_15_7_10_3_1_2891 82 100 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 100 183
  (Polychromatic418967fa.accept_15_6_10_3_1_2844 81 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 100 183 (accept_3_5 80 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 100 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 79 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 100 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 78 100 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 100 183 (accept_3_5 77 100 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 100 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 76 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 100 183
  (Polychromatic418967fa.accept_8_3_4_7_1_475 75 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 100 183 (accept_3_5 74 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 100 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 100 183 (Polychromatic418967fa.accept_11_6_1_7_1_1315 72 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 100 183 (accept_3_5 71 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 100 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 70 100 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 100 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 69 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 100 183 (accept_3_5 68 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 100 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 100 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 66 100 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 100 183 (accept_3_5 65 100 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 100 183 (Polychromatic418967fa.accept_14_8_2_1_1_1652 64 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 100 183
  (Polychromatic418967fa.accept_13_11_9_1_1_1407 63 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 100 183 (accept_3_5 62 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 100 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 100 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 60 100 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 100 183 (accept_3_5 59 100 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 100 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 58 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 100 183
  (Polychromatic418967fa.accept_13_5_9_1_1_1405 57 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 100 183 (accept_3_5 56 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 100 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 100 183 (Polychromatic418967fa.accept_12_6_4_3_1_361 54 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 100 183 (accept_3_5 53 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 100 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 52 100 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 100 183
  (Polychromatic418967fa.accept_8_3_4_7_1_475 51 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 100 183 (accept_3_5 50 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 100 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 100 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 48 100 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 100 183 (accept_3_5 47 100 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 100 183 (Polychromatic418967fa.accept_16_14_4_7_1_2380 46 100 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 100 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 45 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 100 183 (accept_3_5 44 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 100 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 100 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 42 100 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 100 183 (accept_3_5 41 100 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 100 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 40 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 100 183
  (Polychromatic418967fa.accept_11_6_1_7_1_1315 39 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 100 183 (accept_3_5 38 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 100 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 100 183 (Polychromatic418967fa.accept_13_10_9_1_1_5609 36 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 100 183 (accept_3_5 35 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 100 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 34 100 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 100 183
  (Polychromatic418967fa.accept_9_6_1_3_1_191 33 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 100 183 (accept_3_5 32 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 100 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 100 183 (Polychromatic418967fa.accept_12_6_4_3_1_361 30 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 100 183 (accept_3_5 29 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 100 183 (Polychromatic418967fa.accept_11_6_1_7_1_1315 28 100
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 100 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 27 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 100 183 (accept_3_5 26 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 100 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 100 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 24 100 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 100 183 (accept_3_5 23 100 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 100 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 22 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 100 183
  (Polychromatic418967fa.accept_13_8_9_1_1_2147 21 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 100 183 (accept_3_5 20 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 100 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 100 183 (Polychromatic418967fa.accept_12_6_4_3_1_361 18 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 100 183 (accept_3_5 17 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 100 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 16 100 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 100 183
  (Polychromatic418967fa.accept_9_6_1_3_1_191 15 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 100 183 (accept_3_5 14 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 100 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 100 183 (Polychromatic418967fa.accept_16_12_4_7_1_3391 12 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 100 183 (accept_3_5 11 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 100 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 10 100 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 100 183
  (Polychromatic418967fa.accept_15_9_10_3_1_2845 9 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 100 183 (accept_3_5 8 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  100 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 100 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 6 100 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 100 183 (accept_3_5 5 100 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 100 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 4 100 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 100 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 3 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 100 183 (accept_3_5 2 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  100 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 100 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 100 183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 85 99 183 (Eq.refl Bool.true) (allA_succ_of_gcd 84 99 183 3 28 33 61 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 99 183
  (Polychromatic418967fa.accept_13_5_8_1_1_2161 83 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 99 183 (Polychromatic418967fa.accept_19_6_4_12_1_6193 82 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 99 183 3 27 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 99 183 (Polychromatic418967fa.accept_15_5_9_3_1_528 80
  99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 99 183
  (Polychromatic418967fa.accept_16_15_3_7_1_3389 79 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 99 183 3 26 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 77 99 183 (Polychromatic418967fa.accept_13_12_8_1_1_825 77 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 99 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 76 99 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 99 183 3 25 33 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 99 183
  (Polychromatic418967fa.accept_10_4_9_3_1_1907 74 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 99 183 (Polychromatic418967fa.accept_15_13_9_3_1_1949 73 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 99 183 3 24 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 99 183 (Polychromatic418967fa.accept_13_6_8_1_1_2913
  71 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 99 183
  (Polychromatic418967fa.accept_13_5_8_1_1_2161 70 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 99 183 3 23 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 68 99 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 68 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 99 183 (Polychromatic418967fa.accept_18_13_9_3_1_5114 67 99
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 99 183 3 22 33 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 99 183
  (Polychromatic418967fa.accept_15_5_9_3_1_528 65 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 99 183 (Polychromatic418967fa.accept_10_4_9_3_1_1907 64 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 99 183 3 21 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 99 183 (Polychromatic418967fa.accept_18_8_9_3_1_2645
  62 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 99 183
  (Polychromatic418967fa.accept_13_9_8_1_1_824 61 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 99 183 3 20 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 99 183 (Polychromatic418967fa.accept_13_7_8_1_1_2145 59 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 99 183 (Polychromatic418967fa.accept_13_6_8_1_1_2913 58 99 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 99 183 3 19 33 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 99 183
  (Polychromatic418967fa.accept_10_6_9_3_1_935 56 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 99 183 (Polychromatic418967fa.accept_15_10_9_3_1_1947 55 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 99 183 3 18 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 99 183 (Polychromatic418967fa.accept_15_8_9_3_1_1194
  53 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 99 183
  (Polychromatic418967fa.accept_8_4_3_7_1_491 52 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 99 183 3 17 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 99 183 (Polychromatic418967fa.accept_13_11_8_1_1_3815 50 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 99 183 (Polychromatic418967fa.accept_18_13_9_3_1_5114 49 99
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 99 183 3 16 33 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 99 183
  (Polychromatic418967fa.accept_16_15_3_7_1_3389 47 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 99 183 (Polychromatic418967fa.accept_10_6_9_3_1_935 46 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 99 183 3 15 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 99 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 44
  99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 99 183
  (Polychromatic418967fa.accept_15_13_9_3_1_1949 43 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 99 183 3 14 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 99 183 (Polychromatic418967fa.accept_16_9_3_7_1_6883 41 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 99 183 (Polychromatic418967fa.accept_15_10_9_3_1_1947 40 99
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 99 183 3 13 33 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 99 183
  (Polychromatic418967fa.accept_13_12_8_1_1_825 38 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 99 183 (Polychromatic418967fa.accept_13_11_8_1_1_3815 37 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 99 183 3 12 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 99 183 (Polychromatic418967fa.accept_13_9_8_1_1_824 35
  99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 99 183
  (Polychromatic418967fa.accept_10_4_9_3_1_1907 34 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 99 183 3 11 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 99 183 (Polychromatic418967fa.accept_13_6_8_1_1_2913 32 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 99 183 (Polychromatic418967fa.accept_13_5_8_1_1_2161 31 99 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 99 183 3 10 33 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 99 183
  (Polychromatic418967fa.accept_20_9_19_3_1_10531 29 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 99 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 28 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 99 183 3 9 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 99 183 (Polychromatic418967fa.accept_10_6_9_3_1_935 26 99 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 99 183
  (Polychromatic418967fa.accept_13_12_8_1_1_825 25 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 99 183 3 8 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 99 183 (Polychromatic418967fa.accept_15_8_9_3_1_1194 23 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 99 183 (Polychromatic418967fa.accept_13_9_8_1_1_824 22 99 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 99 183 3 7 33 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 99 183
  (Polychromatic418967fa.accept_8_4_3_7_1_491 20 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 99 183 (Polychromatic418967fa.accept_13_6_8_1_1_2913 19 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 99 183 3 6 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 99 183 (Polychromatic418967fa.accept_22_17_11_7_1_8898 17 99
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 99 183
  (Polychromatic418967fa.accept_10_6_9_3_1_935 16 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 99 183 3 5 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 99 183 (Polychromatic418967fa.accept_10_4_9_3_1_1907 14 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 99 183 (Polychromatic418967fa.accept_15_13_9_3_1_1949 13 99
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 99 183 3 4 33 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 99 183
  (Polychromatic418967fa.accept_13_11_8_1_1_3815 11 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 99 183 (Polychromatic418967fa.accept_15_10_9_3_1_1947 10 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 99 183 3 3 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 99 183 (Polychromatic418967fa.accept_15_8_9_3_1_1194 8 99 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 99 183
  (Polychromatic418967fa.accept_13_7_8_1_1_2145 7 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 99 183 3 2 33 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 99 183 (Polychromatic418967fa.accept_13_5_8_1_1_2161 5 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 99 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 4 99 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 99 183 3 1 33 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 99 183
  (Polychromatic418967fa.accept_18_2_9_3_1_3825 2 99 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 99 183 (Polychromatic418967fa.accept_17_1_14_13_1_7966 1 99 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 99
  183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 86 98 183
  (Eq.refl Bool.true) (allA_succ_of_accept 85 98 183 (accept_3_4 85 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 98 183 (Polychromatic418967fa.accept_13_6_7_1_1_335 84 98 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 98 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 83 98 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 98 183 (accept_3_4 82 98 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 98 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 81
  98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 98 183
  (Polychromatic418967fa.accept_11_3_10_7_1_129 80 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 98 183 (accept_3_4 79 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78
  98 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 78 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 98 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 77 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 98 183 (accept_3_4 76 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 98 183 (Polychromatic418967fa.accept_10_5_8_3_1_229 75 98 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 98 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 74 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 98 183 (accept_3_4 73 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72
  98 183 (Polychromatic418967fa.accept_15_12_8_3_1_1995 72 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 98 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 98 183 (accept_3_4 70 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 98 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 98 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 98 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 68 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 98 183 (accept_3_4 67 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66
  98 183 (Polychromatic418967fa.accept_10_6_8_3_1_930 66 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 98 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 65 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 98 183 (accept_3_4 64 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 98 183 (Polychromatic418967fa.accept_13_11_7_1_1_1386 63 98 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 98 183
  (Polychromatic418967fa.accept_20_2_18_3_1_4519 62 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 98 183 (accept_3_4 61 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60
  98 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 60 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 98 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 98 183 (accept_3_4 58 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 98 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 98 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 98 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 56 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 98 183 (accept_3_4 55 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  98 183 (Polychromatic418967fa.accept_12_6_2_3_1_354 54 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 98 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 98 183 (accept_3_4 52 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 98 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 51 98 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 98 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 50 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 98 183 (accept_3_4 49 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  98 183 (Polychromatic418967fa.accept_18_12_8_3_1_1627 48 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 98 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 98 183 (accept_3_4 46 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 98 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 98 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 98 183
  (Polychromatic418967fa.accept_16_12_2_7_1_6853 44 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 98 183 (accept_3_4 43 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  98 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 42 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 98 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 98 183 (accept_3_4 40 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 98 183 (Polychromatic418967fa.accept_15_9_8_3_1_557 39 98 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 98 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 38 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 98 183 (accept_3_4 37 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  98 183 (Polychromatic418967fa.accept_10_6_8_3_1_930 36 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 98 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 98 183 (accept_3_4 34 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 98 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 98 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 98 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 32 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 98 183 (accept_3_4 31 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  98 183 (Polychromatic418967fa.accept_12_6_2_3_1_354 30 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 98 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 98 183 (accept_3_4 28 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 98 183 (Polychromatic418967fa.accept_15_12_8_3_1_1995 27 98 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 98 183
  (Polychromatic418967fa.accept_10_6_8_3_1_930 26 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 98 183 (accept_3_4 25 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  98 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 24 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 98 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 98 183 (accept_3_4 22 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 98 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 98 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 98 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 20 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 98 183 (accept_3_4 19 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  98 183 (Polychromatic418967fa.accept_12_6_2_3_1_354 18 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 98 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 98 183 (accept_3_4 16 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 98 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 98 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 98 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 14 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 98 183 (accept_3_4 13 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  98 183 (Polychromatic418967fa.accept_15_12_8_3_1_1995 12 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 98 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 98 183 (accept_3_4 10 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 98 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 98 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 98 183
  (Polychromatic418967fa.accept_13_8_7_1_1_1385 8 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 98 183 (accept_3_4 7 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 98
  183 (Polychromatic418967fa.accept_9_6_8_3_1_183 6 98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 98 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 98 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 98 183 (accept_3_4 4 98 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 98 183 (Polychromatic418967fa.accept_11_3_10_7_1_129 3 98 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 98 183 (Polychromatic418967fa.accept_9_2_8_3_1_181 2
  98 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 98 183 (accept_3_4 1 98 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 98
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 87 97 183
  (Eq.refl Bool.true) (allA_succ_of_accept 86 97 183 (accept_3_5 86 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 97 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 85 97 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 97 183 (Polychromatic418967fa.accept_10_4_7_3_1_54 84 97 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 97 183 (accept_3_5 83 97 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 97 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 82
  97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 97 183
  (Polychromatic418967fa.accept_12_9_1_3_1_350 81 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 97 183 (accept_3_5 80 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79
  97 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 79 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 97 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 78 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 97 183 (accept_3_5 77 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 97 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 97 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 97 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 75 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 97 183 (accept_3_5 74 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73
  97 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 73 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 97 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 72 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 97 183 (accept_3_5 71 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 97 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 97 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 97 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 69 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 97 183 (accept_3_5 68 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67
  97 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 67 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 97 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 97 183 (accept_3_5 65 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 97 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 97 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 97 183
  (Polychromatic418967fa.accept_14_7_13_1_1_922 63 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 97 183 (accept_3_5 62 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  97 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 61 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 97 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 60 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 97 183 (accept_3_5 59 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 97 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 97 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 97 183
  (Polychromatic418967fa.accept_11_2_9_7_1_124 57 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 97 183 (accept_3_5 56 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  97 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 55 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 97 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 97 183 (accept_3_5 53 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 97 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 97 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 97 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 51 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 97 183 (accept_3_5 50 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  97 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 49 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 97 183 (Polychromatic418967fa.accept_13_9_6_1_1_2902 48 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 97 183 (accept_3_5 47 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 97 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 97 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 97 183
  (Polychromatic418967fa.accept_10_5_7_3_1_561 45 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 97 183 (accept_3_5 44 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  97 183 (Polychromatic418967fa.accept_31_12_4_28_1_10552 43 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 97 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 97 183 (accept_3_5 41 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 97 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 97 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 97 183
  (Polychromatic418967fa.accept_19_1_2_12_1_7725 39 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 97 183 (accept_3_5 38 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  97 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 37 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 97 183 (Polychromatic418967fa.accept_10_6_7_3_1_547 36 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 97 183 (accept_3_5 35 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 97 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 97 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 97 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 33 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 97 183 (accept_3_5 32 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  97 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 31 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 97 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 97 183 (accept_3_5 29 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 97 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 97 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 97 183
  (Polychromatic418967fa.accept_11_5_9_7_1_411 27 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 97 183 (accept_3_5 26 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  97 183 (Polychromatic418967fa.accept_10_5_7_3_1_561 25 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 97 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 24 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 97 183 (accept_3_5 23 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 97 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 97 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 97 183
  (Polychromatic418967fa.accept_12_9_1_3_1_350 21 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 97 183 (accept_3_5 20 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  97 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 19 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 97 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 97 183 (accept_3_5 17 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 97 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 97 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 97 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 15 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 97 183 (accept_3_5 14 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  97 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 13 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 97 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 97 183 (accept_3_5 11 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 97 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 97 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 97 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 9 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 97 183 (accept_3_5 8 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 97
  183 (Polychromatic418967fa.accept_13_7_6_1_1_368 7 97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 97 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 97 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 97 183 (accept_3_5 5 97 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 97 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 97 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 97 183 (Polychromatic418967fa.accept_13_3_6_1_1_3797 3
  97 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 97 183 (accept_3_5 2 97 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 97 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 1 97
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 97
  183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 88 96 183
  (Eq.refl Bool.true) (allA_succ_of_gcd 87 96 183 3 29 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 86 96 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 86 96 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 96 183
  (Polychromatic418967fa.accept_9_4_6_3_1_179 85 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 96 183 3 28 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 83 96 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 83 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 96 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 82 96 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 96 183 3 27 32 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 96 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 80 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 96 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 79 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 96 183 3 26 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 96 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 77
  96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 96 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 76 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 96 183 3 25 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 74 96 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 74 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 96 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 73 96 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 96 183 3 24 32 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 96 183
  (Polychromatic418967fa.accept_9_8_6_3_1_457 71 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 96 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 70 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 96 183 3 23 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 96 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 68
  96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 96 183
  (Polychromatic418967fa.accept_7_4_5_1_1_418 67 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 96 183 3 22 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 65 96 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 65 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 96 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 64 96 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 96 183 3 21 32 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 96 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 62 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 96 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 61 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 96 183 3 20 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 96 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 59
  96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 96 183
  (Polychromatic418967fa.accept_9_4_6_3_1_179 58 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 96 183 3 19 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 56 96 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 56 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 96 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 55 96 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 96 183 3 18 32 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 96 183
  (Polychromatic418967fa.accept_7_4_5_1_1_418 53 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 96 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 52 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 96 183 3 17 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 96 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 50
  96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 96 183
  (Polychromatic418967fa.accept_9_4_6_3_1_179 49 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 96 183 3 16 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 96 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 47 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 96 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 46 96 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 96 183 3 15 32 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 96 183
  (Polychromatic418967fa.accept_9_8_6_3_1_457 44 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 96 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 43 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 96 183 3 14 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 96 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 41
  96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 96 183
  (Polychromatic418967fa.accept_9_4_6_3_1_179 40 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 96 183 3 13 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 96 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 38 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 96 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 37 96 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 96 183 3 12 32 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 96 183
  (Polychromatic418967fa.accept_9_8_6_3_1_457 35 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 96 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 34 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 96 183 3 11 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 96 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 32
  96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 96 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 31 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 96 183 3 10 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 96 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 29 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 96 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 28 96 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 96 183 3 9 32 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 96 183
  (Polychromatic418967fa.accept_9_8_6_3_1_457 26 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 96 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 25 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 96 183 3 8 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 96 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 23 96 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 96 183
  (Polychromatic418967fa.accept_9_4_6_3_1_179 22 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 96 183 3 7 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 96 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 20 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 96 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 19 96 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 96 183 3 6 32 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 96 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 17 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 96 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 16 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 96 183 3 5 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 96 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 14 96 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 96 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 13 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 96 183 3 4 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 96 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 11 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 96 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 10 96 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 96 183 3 3 32 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 96 183
  (Polychromatic418967fa.accept_9_8_6_3_1_457 8 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 96 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 7 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 96 183 3 2 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 96 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 5 96 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 96 183
  (Polychromatic418967fa.accept_7_4_5_1_1_418 4 96 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 96 183 3 1 32 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 96 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 2 96 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 96 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 1 96 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 96
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 89 95 183
  (Eq.refl Bool.true) (allA_succ_of_accept 88 95 183 (accept_3_4 88 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 87 95 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 87 95 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 95 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 86 95 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 95 183 (accept_3_4 85 95 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 95 183 (Polychromatic418967fa.accept_15_9_5_3_1_554
  84 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 95 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 83 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 95 183 (accept_3_4 82 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81
  95 183 (Polychromatic418967fa.accept_12_9_11_3_1_772 81 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 95 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 80 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 95 183 (accept_3_4 79 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 95 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 78 95 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 95 183
  (Polychromatic418967fa.accept_10_7_5_3_1_542 77 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 95 183 (accept_3_4 76 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75
  95 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 75 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 95 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 74 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 95 183 (accept_3_4 73 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 95 183 (Polychromatic418967fa.accept_10_2_5_3_1_1408 72 95 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 95 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 71 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 95 183 (accept_3_4 70 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69
  95 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 69 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 95 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 95 183 (accept_3_4 67 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 95 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 66 95 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 95 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 65 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 95 183 (accept_3_4 64 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63
  95 183 (Polychromatic418967fa.accept_25_13_20_8_1_6726 63 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 95 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 62 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 95 183 (accept_3_4 61 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 95 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 60 95 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 95 183
  (Polychromatic418967fa.accept_7_3_4_1_1_71 59 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 95 183 (accept_3_4 58 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  95 183 (Polychromatic418967fa.accept_10_7_5_3_1_542 57 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 95 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 95 183 (accept_3_4 55 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 95 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 54 95 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 95 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 53 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 95 183 (accept_3_4 52 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  95 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 51 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 95 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 50 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 95 183 (accept_3_4 49 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 95 183 (Polychromatic418967fa.accept_10_8_5_3_1_543 48 95 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 95 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 47 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 95 183 (accept_3_4 46 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  95 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 45 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 95 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 95 183 (accept_3_4 43 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 95 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 42 95 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 95 183
  (Polychromatic418967fa.accept_23_18_3_22_1_10551 41 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 95 183 (accept_3_4 40 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 95 183 (Polychromatic418967fa.accept_15_9_5_3_1_554 39 95 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 95 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 38 95 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 95 183 (accept_3_4 37 95 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 95 183 (Polychromatic418967fa.accept_13_10_4_1_1_2142
  36 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 95 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 35 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 95 183 (accept_3_4 34 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  95 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 33 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 95 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 95 183 (accept_3_4 31 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 95 183 (Polychromatic418967fa.accept_16_14_15_7_1_5655 30 95 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 95 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 29 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 95 183 (accept_3_4 28 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  95 183 (Polychromatic418967fa.accept_10_7_5_3_1_542 27 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 95 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 95 183 (accept_3_4 25 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 95 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 24 95 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 95 183
  (Polychromatic418967fa.accept_13_10_4_1_1_2142 23 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 95 183 (accept_3_4 22 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  95 183 (Polychromatic418967fa.accept_12_9_11_3_1_772 21 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 95 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 95 183 (accept_3_4 19 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 95 183 (Polychromatic418967fa.accept_10_8_5_3_1_543 18 95 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 95 183
  (Polychromatic418967fa.accept_7_3_4_1_1_71 17 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 95 183 (accept_3_4 16 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  95 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 15 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 95 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 95 183 (accept_3_4 13 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 95 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 12 95 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 95 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 11 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 95 183 (accept_3_4 10 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  95 183 (Polychromatic418967fa.accept_12_9_11_3_1_772 9 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 95 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 95 183 (accept_3_4 7 95 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 95 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 6 95 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 95 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 5 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 95 183 (accept_3_4 4 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 95
  183 (Polychromatic418967fa.accept_7_3_4_1_1_71 3 95 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 95 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 95 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 95 183 (accept_3_4 1 95 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 95 183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 90 94 183 (Eq.refl Bool.true) (allA_succ_of_accept 89 94 183 (accept_3_5 89 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 94 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 88 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 94 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 87 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 94 183 (accept_3_5 86 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85
  94 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 85 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 94 183 (Polychromatic418967fa.accept_13_6_3_1_1_1413 84 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 94 183 (accept_3_5 83 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 94 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 82 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 94 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 81 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 94 183 (accept_3_5 80 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79
  94 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 79 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 94 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 78 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 94 183 (accept_3_5 77 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 94 183 (Polychromatic418967fa.accept_13_11_3_1_1_1397 76 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 94 183
  (Polychromatic418967fa.accept_7_5_3_1_1_424 75 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 94 183 (accept_3_5 74 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73
  94 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 94 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 72 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 94 183 (accept_3_5 71 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 94 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 70 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 94 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 69 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 94 183 (accept_3_5 68 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67
  94 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 94 183 (Polychromatic418967fa.accept_12_6_10_3_1_1313 66 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 94 183 (accept_3_5 65 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 94 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 64 94 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 94 183
  (Polychromatic418967fa.accept_13_11_3_1_1_1397 63 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 94 183 (accept_3_5 62 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  94 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 94 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 60 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 94 183 (accept_3_5 59 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 94 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 58 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 94 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 57 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 94 183 (accept_3_5 56 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  94 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 94 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 54 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 94 183 (accept_3_5 53 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 94 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 52 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 94 183
  (Polychromatic418967fa.accept_7_2_3_1_1_10 51 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 94 183 (accept_3_5 50 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  94 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 94 183 (Polychromatic418967fa.accept_20_8_14_3_1_9074 48 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 94 183 (accept_3_5 47 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 94 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 46 94 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 94 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 45 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 94 183 (accept_3_5 44 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  94 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 94 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 42 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 94 183 (accept_3_5 41 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 94 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 40 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 94 183
  (Polychromatic418967fa.accept_7_4_3_1_1_87 39 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 94 183 (accept_3_5 38 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  94 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 94 183 (Polychromatic418967fa.accept_16_4_14_7_1_5641 36 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 94 183 (accept_3_5 35 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 94 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 34 94 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 94 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 33 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 94 183 (accept_3_5 32 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  94 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 94 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 30 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 94 183 (accept_3_5 29 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 94 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 28 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 94 183
  (Polychromatic418967fa.accept_10_7_4_3_1_560 27 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 94 183 (accept_3_5 26 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  94 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 94 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 24 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 94 183 (accept_3_5 23 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 94 183 (Polychromatic418967fa.accept_15_7_4_3_1_1930 22 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 94 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 94 183 (accept_3_5 20 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  94 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 94 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 18 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 94 183 (accept_3_5 17 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 94 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 16 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 94 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 15 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 94 183 (accept_3_5 14 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  94 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 94 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 12 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 94 183 (accept_3_5 11 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 94 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 10 94 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 94 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 94 183 (accept_3_5 8 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 94
  183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 94 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 6 94 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 94 183 (accept_3_5 5 94 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 94 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 4 94 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 94 183 (Polychromatic418967fa.accept_21_3_10_15_1_4266
  3 94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 94 183 (accept_3_5 2 94
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 94 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 1
  94 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 94
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 91 93 183
  (Eq.refl Bool.true) (allA_succ_of_gcd 90 93 183 3 30 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 89 93 183 (Polychromatic418967fa.accept_12_5_9_3_1_85 89 93 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 93 183
  (Polychromatic418967fa.accept_17_3_8_13_1_5361 88 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 93 183 3 29 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 86 93 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 86 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 93 183 (Polychromatic418967fa.accept_12_1_9_3_1_370 85 93 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 93 183 3 28 31 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 93 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 83 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 93 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 82 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 93 183 3 27 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 93 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 80
  93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 93 183
  (Polychromatic418967fa.accept_12_7_9_3_1_767 79 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 93 183 3 26 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 77 93 183 (Polychromatic418967fa.accept_12_5_9_3_1_85 77 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 93 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 76 93 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 93 183 3 25 31 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 93 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 74 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 93 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 73 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 93 183 3 24 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 93 183 (Polychromatic418967fa.accept_12_11_9_3_1_792
  71 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 93 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 70 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 93 183 3 23 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 68 93 183 (Polychromatic418967fa.accept_13_3_2_1_1_2907 68 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 93 183 (Polychromatic418967fa.accept_12_7_9_3_1_767 67 93 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 93 183 3 22 31 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 93 183
  (Polychromatic418967fa.accept_12_5_9_3_1_85 65 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 93 183 (Polychromatic418967fa.accept_11_9_5_7_1_815 64 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 93 183 3 21 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 93 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 62
  93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 93 183
  (Polychromatic418967fa.accept_12_1_9_3_1_370 61 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 93 183 3 20 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 93 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 59 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 93 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 93 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 93 183 3 19 31 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 93 183
  (Polychromatic418967fa.accept_17_5_8_13_1_7994 56 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 93 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 55 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 93 183 3 18 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 93 183 (Polychromatic418967fa.accept_11_9_5_7_1_815 53
  93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 93 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 52 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 93 183 3 17 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 93 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 50 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 93 183 (Polychromatic418967fa.accept_12_1_9_3_1_370 49 93 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 93 183 3 16 31 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 93 183
  (Polychromatic418967fa.accept_12_11_9_3_1_792 47 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 93 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 93 183 3 15 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 93 183
  (Polychromatic418967fa.accept_19_6_17_12_1_10550 44 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 93 183 (Polychromatic418967fa.accept_12_7_9_3_1_767 43 93 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 93 183 3 14 31 61 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 93 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 41 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 93 183 (Polychromatic418967fa.accept_19_2_17_12_1_6097 40 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 93 183 3 13 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 93 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 38
  93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 93 183
  (Polychromatic418967fa.accept_12_1_9_3_1_370 37 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 93 183 3 12 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 93 183 (Polychromatic418967fa.accept_12_11_9_3_1_792 35 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 93 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 93 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 93 183 3 11 31 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 93 183
  (Polychromatic418967fa.accept_13_6_2_1_1_2137 32 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 93 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 31 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 93 183 3 10 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 93 183 (Polychromatic418967fa.accept_12_5_9_3_1_85 29
  93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 93 183
  (Polychromatic418967fa.accept_20_8_13_3_1_9081 28 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 93 183 3 9 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 93 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 93 183 (Polychromatic418967fa.accept_12_1_9_3_1_370 25 93 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 93 183 3 8 31 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 93 183
  (Polychromatic418967fa.accept_12_11_9_3_1_792 23 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 93 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 93 183 3 7 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 93 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 20 93 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 93 183
  (Polychromatic418967fa.accept_12_7_9_3_1_767 19 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 93 183 3 6 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 93 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 17 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 93 183 (Polychromatic418967fa.accept_13_3_2_1_1_2907 16 93 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 93 183 3 5 31 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 93 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 14 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 93 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 13 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 93 183 3 4 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 93 183 (Polychromatic418967fa.accept_12_11_9_3_1_792 11 93 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 93 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 10 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 93 183 3 3 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 93 183 (Polychromatic418967fa.accept_14_8_9_1_1_3313 8 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 93 183 (Polychromatic418967fa.accept_12_7_9_3_1_767 7 93 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 93 183 3 2 31 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 93 183
  (Polychromatic418967fa.accept_12_5_9_3_1_85 5 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 93 183 (Polychromatic418967fa.accept_16_4_13_7_1_4522 4 93 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 93 183 3 1 31 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 93 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 93 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 93 183
  (Polychromatic418967fa.accept_12_1_9_3_1_370 1 93 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 93 183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  92 183 (allA_succ_of_accept 91 92 183 (accept_3_4 91 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 90 92 183 (Polychromatic418967fa.accept_12_6_8_3_1_82 90 92 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 92 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 89 92 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 92 183 (accept_3_4 88 92 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 92 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 87
  92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 92 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 86 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 92 183 (accept_3_4 85 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84
  92 183 (Polychromatic418967fa.accept_16_4_12_7_1_4475 84 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 92 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 83 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 92 183 (accept_3_4 82 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 92 183 (Polychromatic418967fa.accept_10_1_2_3_1_1910 81 92 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 92 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 80 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 92 183 (accept_3_4 79 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78
  92 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 78 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 92 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 77 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 92 183 (accept_3_4 76 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 92 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 75 92 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 92 183
  (Polychromatic418967fa.accept_11_8_4_7_1_1303 74 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 92 183 (accept_3_4 73 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72
  92 183 (Polychromatic418967fa.accept_14_2_8_1_1_1647 72 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 92 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 92 183 (accept_3_4 70 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 92 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 69 92 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 92 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 68 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 92 183 (accept_3_4 67 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66
  92 183 (Polychromatic418967fa.accept_12_6_8_3_1_82 66 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 92 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 65 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 92 183 (accept_3_4 64 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 92 183 (Polychromatic418967fa.accept_11_8_4_7_1_1303 63 92 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 92 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 62 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 92 183 (accept_3_4 61 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60
  92 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 60 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 92 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 92 183 (accept_3_4 58 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 92 183 (Polychromatic418967fa.accept_15_12_2_3_1_1146 57 92 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 92 183
  (Polychromatic418967fa.accept_16_8_12_7_1_2399 56 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 92 183 (accept_3_4 55 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  92 183 (Polychromatic418967fa.accept_12_6_8_3_1_82 54 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 92 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 92 183 (accept_3_4 52 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 92 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 51 92 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 92 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 50 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 92 183 (accept_3_4 49 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  92 183 (Polychromatic418967fa.accept_18_12_2_3_1_6414 48 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 92 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 92 183 (accept_3_4 46 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 92 183 (Polychromatic418967fa.accept_10_5_2_3_1_239 45 92 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 92 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 44 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 92 183 (accept_3_4 43 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  92 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 42 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 92 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 92 183 (accept_3_4 40 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 92 183 (Polychromatic418967fa.accept_21_18_8_15_1_5745 39 92 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 92 183
  (Polychromatic418967fa.accept_21_17_8_15_1_10549 38 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 92 183 (accept_3_4 37 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 92 183 (Polychromatic418967fa.accept_11_3_4_7_1_114 36 92 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 92 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 92 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 92 183 (accept_3_4 34 92 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 92 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 33
  92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 92 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 32 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 92 183 (accept_3_4 31 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  92 183 (Polychromatic418967fa.accept_11_8_4_7_1_1303 30 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 92 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 92 183 (accept_3_4 28 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 92 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 27 92 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 92 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 26 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 92 183 (accept_3_4 25 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  92 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 24 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 92 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 92 183 (accept_3_4 22 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 92 183 (Polychromatic418967fa.accept_10_1_2_3_1_1910 21 92 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 92 183
  (Polychromatic418967fa.accept_15_5_2_3_1_4876 20 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 92 183 (accept_3_4 19 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  92 183 (Polychromatic418967fa.accept_12_6_8_3_1_82 18 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 92 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 92 183 (accept_3_4 16 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 92 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 92 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 92 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 14 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 92 183 (accept_3_4 13 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  92 183 (Polychromatic418967fa.accept_15_12_2_3_1_1146 12 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 92 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 92 183 (accept_3_4 10 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 92 183 (Polychromatic418967fa.accept_14_9_8_1_1_2381 9 92 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 92 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 8 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 92 183 (accept_3_4 7 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 92
  183 (Polychromatic418967fa.accept_9_6_2_3_1_771 6 92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 92 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 92 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 92 183 (accept_3_4 4 92 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 92 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 3 92 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 92 183 (Polychromatic418967fa.accept_14_2_8_1_1_1647 2
  92 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 92 183 (accept_3_4 1 92 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 92
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 91 183
  (allA_succ_of_accept 90 91 183 (Polychromatic418967fa.accept_14_6_7_1_1_78 90 91 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 91 183 (accept_3_5 89 91 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 91 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 88 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 91 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 87
  91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 91 183 (accept_3_5 86 91
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 91 183
  (Polychromatic418967fa.accept_9_4_1_3_1_190 85 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 91 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 84 91 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 91 183 (accept_3_5 83 91 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 91 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 82 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 91 183 (Polychromatic418967fa.accept_11_4_3_7_1_828
  81 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 91 183 (accept_3_5 80
  91 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 91 183
  (Polychromatic418967fa.accept_9_7_1_3_1_443 79 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 91 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 78 91 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 91 183 (accept_3_5 77 91 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 91 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 91 183
  (Polychromatic418967fa.accept_17_7_6_13_1_10548 75 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 91 183 (accept_3_5 74 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73
  91 183 (Polychromatic418967fa.accept_15_13_1_3_1_1972 73 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 91 183 (Polychromatic418967fa.accept_10_2_1_3_1_233 72 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 91 183 (accept_3_5 71 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 91 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 70 91 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 91 183
  (Polychromatic418967fa.accept_9_6_1_3_1_191 69 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 91 183 (accept_3_5 68 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67
  91 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 67 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 91 183 (Polychromatic418967fa.accept_15_6_1_3_1_2852 66 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 91 183 (accept_3_5 65 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 91 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 91 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 91 183
  (Polychromatic418967fa.accept_16_15_11_7_1_6951 63 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 91 183 (accept_3_5 62 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  91 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 61 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 91 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 60 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 91 183 (accept_3_5 59 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 91 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 58 91 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 91 183
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 57 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 91 183 (accept_3_5 56 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  91 183 (Polychromatic418967fa.accept_14_13_7_1_1_1618 55 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 91 183 (Polychromatic418967fa.accept_11_10_3_7_1_2564 54 91 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 91 183 (accept_3_5 53 91 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 91 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 91 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 91 183
  (Polychromatic418967fa.accept_9_6_1_3_1_191 51 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 91 183 (accept_3_5 50 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  91 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 49 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 91 183 (Polychromatic418967fa.accept_10_8_1_3_1_1374 48 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 91 183 (accept_3_5 47 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 91 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 91 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 91 183
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 45 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 91 183 (accept_3_5 44 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  91 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 43 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 91 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 42 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 91 183 (accept_3_5 41 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 91 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 91 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 91 183
  (Polychromatic418967fa.accept_21_18_7_15_1_2877 39 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 91 183 (accept_3_5 38 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  91 183 (Polychromatic418967fa.accept_11_4_3_7_1_828 37 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 91 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 36 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 91 183 (accept_3_5 35 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 91 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 91 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 91 183
  (Polychromatic418967fa.accept_9_6_1_3_1_191 33 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 91 183 (accept_3_5 32 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  91 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 31 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 91 183 (Polychromatic418967fa.accept_18_12_1_3_1_7843 30 91 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 91 183 (accept_3_5 29 91 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 91 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 91 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 91 183
  (Polychromatic418967fa.accept_14_13_7_1_1_1618 27 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 91 183 (accept_3_5 26 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  91 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 25 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 91 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 24 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 91 183 (accept_3_5 23 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 91 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 91 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 91 183
  (Polychromatic418967fa.accept_11_10_3_7_1_2564 21 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 91 183 (accept_3_5 20 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  91 183 (Polychromatic418967fa.accept_15_4_1_3_1_1922 19 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 91 183 (Polychromatic418967fa.accept_10_8_1_3_1_1374 18 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 91 183 (accept_3_5 17 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 91 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 91 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 91 183
  (Polychromatic418967fa.accept_9_6_1_3_1_191 15 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 91 183 (accept_3_5 14 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  91 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 13 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 91 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 12 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 91 183 (accept_3_5 11 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 91 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 91 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 91 183
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 9 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 91 183 (accept_3_5 8 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 91
  183 (Polychromatic418967fa.accept_9_7_1_3_1_443 7 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 91 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 6 91 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 91 183 (accept_3_5 5 91 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 91 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 91 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 91 183 (Polychromatic418967fa.accept_16_3_11_7_1_770 3
  91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 91 183 (accept_3_5 2 91 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 91 183 (Polychromatic418967fa.accept_21_1_7_15_1_4259
  1 91 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 91
  183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 90 183
  (allA_succ_of_accept 89 90 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 89 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 90 183 (Polychromatic418967fa.accept_12_4_6_3_1_332 88 90 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 90 183 3 29 30 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 90 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 86 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 90 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 85 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 90 183 3 28 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 90 183 (Polychromatic418967fa.accept_13_5_12_1_1_2123
  83 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 90 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 82 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 90 183 3 27 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 80 90 183 (Polychromatic418967fa.accept_12_8_6_3_1_366 80 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 90 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 79 90 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 90 183 3 26 30 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 90 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 77 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 90 183 (Polychromatic418967fa.accept_12_4_6_3_1_332 76 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 90 183 3 25 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 90 183 (Polychromatic418967fa.accept_12_2_6_3_1_331 74
  90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 90 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 73 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 90 183 3 24 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 90 183 (Polychromatic418967fa.accept_20_11_10_3_1_10529 71 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 90 183 (Polychromatic418967fa.accept_12_10_6_3_1_786 70 90 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 90 183 3 23 30 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 90 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 68 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 90 183 (Polychromatic418967fa.accept_13_2_12_1_1_343 67 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 90 183 3 22 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 90 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 65 90
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 90 183
  (Polychromatic418967fa.accept_11_9_2_7_1_1298 64 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 90 183 3 21 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 90 183 (Polychromatic418967fa.accept_12_2_6_3_1_331 62 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 90 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 90 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 90 183 3 20 30 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 90 183
  (Polychromatic418967fa.accept_17_8_5_13_1_4158 59 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 90 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 58 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 90 183 3 19 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 90 183 (Polychromatic418967fa.accept_12_8_6_3_1_366 56
  90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 90 183
  (Polychromatic418967fa.accept_19_17_14_12_1_2263 55 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 54 90 183 3 18 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 53 90 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 90 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 90 183
  (Polychromatic418967fa.accept_12_4_6_3_1_332 52 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 90 183 3 17 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 90 183 (Polychromatic418967fa.accept_12_2_6_3_1_331 50 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 90 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 90 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 90 183 3 16 30 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 90 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 47 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 90 183 (Polychromatic418967fa.accept_12_10_6_3_1_786 46 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 90 183 3 15 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 90 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 44
  90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 90 183
  (Polychromatic418967fa.accept_17_9_5_13_1_2033 43 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 90 183 3 14 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 90 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 90 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 40 90 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 90 183 3 13 30 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 90 183
  (Polychromatic418967fa.accept_12_2_6_3_1_331 38 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 90 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 90 183 3 12 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 90 183 (Polychromatic418967fa.accept_14_7_6_1_1_1656
  35 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 90 183
  (Polychromatic418967fa.accept_12_10_6_3_1_786 34 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 90 183 3 11 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 90 183 (Polychromatic418967fa.accept_12_8_6_3_1_366 32 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 90 183 (Polychromatic418967fa.accept_11_9_2_7_1_1298 31 90 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 90 183 3 10 30 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 90 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 29 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 90 183 (Polychromatic418967fa.accept_12_4_6_3_1_332 28 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 90 183 3 9 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 90 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 26 90 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 90 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 25 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 90 183 3 8 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 90 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 23 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 90 183 (Polychromatic418967fa.accept_12_10_6_3_1_786 22 90 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 90 183 3 7 30 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 90 183
  (Polychromatic418967fa.accept_11_9_2_7_1_1298 20 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 90 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 19 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 90 183 3 6 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 90 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 90 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 90 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 16 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 90 183 3 5 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 90 183 (Polychromatic418967fa.accept_12_2_6_3_1_331 14 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 90 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 90 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 90 183 3 4 30 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 90 183
  (Polychromatic418967fa.accept_13_11_12_1_1_2154 11 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 90 183 (Polychromatic418967fa.accept_12_10_6_3_1_786 10 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 90 183 3 3 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 90 183 (Polychromatic418967fa.accept_12_8_6_3_1_366 8 90 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 90 183
  (Polychromatic418967fa.accept_14_7_6_1_1_1656 7 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 90 183 3 2 30 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 90 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 90 183 (Polychromatic418967fa.accept_12_4_6_3_1_332 4 90 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 90 183 3 1 30 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 90 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 2 90 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 90 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 90 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 90
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 89 183
  (allA_succ_of_accept 88 89 183 (accept_3_4 88 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87
  89 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 87 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 89 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 86 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 89 183 (accept_3_4 85 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 89 183 (Polychromatic418967fa.accept_10_4_9_3_1_1907 84 89 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 89 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 83 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 89 183 (accept_3_4 82 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81
  89 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 81 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 89 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 80 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 89 183 (accept_3_4 79 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 89 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 78 89 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 89 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 77 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 89 183 (accept_3_4 76 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75
  89 183 (Polychromatic418967fa.accept_13_10_11_1_1_2152 75 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 89 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 74 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 89 183 (accept_3_4 73 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 89 183 (Polychromatic418967fa.accept_11_6_1_7_1_1315 72 89 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 89 183
  (Polychromatic418967fa.accept_15_11_14_3_1_1965 71 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 89 183 (accept_3_4 70 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69
  89 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 69 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 89 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 89 183 (accept_3_4 67 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 89 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 89 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 89 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 65 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 89 183 (accept_3_4 64 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63
  89 183 (Polychromatic418967fa.accept_19_6_13_12_1_6220 63 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 89 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 62 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 89 183 (accept_3_4 61 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 89 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 60 89 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 89 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 59 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 89 183 (accept_3_4 58 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  89 183 (Polychromatic418967fa.accept_12_9_5_3_1_782 57 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 89 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 89 183 (accept_3_4 55 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 89 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 89 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 89 183
  (Polychromatic418967fa.accept_7_4_5_1_1_418 53 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 89 183 (accept_3_4 52 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  89 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 51 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 89 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 50 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 89 183 (accept_3_4 49 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 89 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 48 89 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 89 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 47 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 89 183 (accept_3_4 46 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  89 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 45 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 89 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 89 183 (accept_3_4 43 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 89 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 89 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 89 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 41 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 89 183 (accept_3_4 40 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  89 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 39 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 89 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 89 183 (accept_3_4 37 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 89 183 (Polychromatic418967fa.accept_10_6_9_3_1_935 36 89 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 89 183
  (Polychromatic418967fa.accept_13_9_11_1_1_1375 35 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 89 183 (accept_3_4 34 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  89 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 33 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 89 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 89 183 (accept_3_4 31 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 89 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 89 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 89 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 29 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 89 183 (accept_3_4 28 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  89 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 27 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 89 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 89 183 (accept_3_4 25 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 89 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 24 89 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 89 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 23 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 89 183 (accept_3_4 22 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  89 183 (Polychromatic418967fa.accept_12_9_5_3_1_782 21 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 89 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 89 183 (accept_3_4 19 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 89 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 89 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 89 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 17 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 89 183 (accept_3_4 16 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  89 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 89 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 89 183 (accept_3_4 13 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 89 183 (Polychromatic418967fa.accept_13_12_11_1_1_2920 12 89 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 89 183
  (Polychromatic418967fa.accept_7_4_5_1_1_418 11 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 89 183 (accept_3_4 10 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  89 183 (Polychromatic418967fa.accept_12_9_5_3_1_782 9 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 89 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 89 183 (accept_3_4 7 89 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 89 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 89 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 89 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 5 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 89 183 (accept_3_4 4 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 89
  183 (Polychromatic418967fa.accept_7_3_5_1_1_72 3 89 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 89 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 89 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 89 183 (accept_3_4 1 89 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 89 183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 88 183 (allA_succ_of_accept 87 88 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 87 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 88 183 (accept_3_5 86 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 88 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 85 88 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 88 183
  (Polychromatic418967fa.accept_15_9_13_3_1_535 84 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 88 183 (accept_3_5 83 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82
  88 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 82 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 88 183 (Polychromatic418967fa.accept_10_1_8_3_1_947 81 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 88 183 (accept_3_5 80 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 88 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 79 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 88 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 78 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 88 183 (accept_3_5 77 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76
  88 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 76 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 88 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 75 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 88 183 (accept_3_5 74 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 88 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 88 183
  (Polychromatic418967fa.accept_15_12_13_3_1_1915 72 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 88 183 (accept_3_5 71 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  88 183 (Polychromatic418967fa.accept_15_10_13_3_1_4816 70 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 88 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 69 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 88 183 (accept_3_5 68 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 88 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 88 183
  (Polychromatic418967fa.accept_7_3_4_1_1_71 66 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 88 183 (accept_3_5 65 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  88 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 64 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 88 183 (Polychromatic418967fa.accept_13_11_10_1_1_1409 63 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 88 183 (accept_3_5 62 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 88 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 88 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 88 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 60 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 88 183 (accept_3_5 59 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  88 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 58 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 88 183 (Polychromatic418967fa.accept_15_12_13_3_1_1915 57 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 88 183 (accept_3_5 56 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 88 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 88 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 88 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 54 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 88 183 (accept_3_5 53 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  88 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 52 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 88 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 51 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 88 183 (accept_3_5 50 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 88 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 88 183
  (Polychromatic418967fa.accept_13_9_10_1_1_1389 48 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 88 183 (accept_3_5 47 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  88 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 46 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 88 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 45 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 88 183 (accept_3_5 44 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 88 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 88 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 42 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 88 183 (accept_3_5 41 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  88 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 40 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 88 183 (Polychromatic418967fa.accept_14_11_4_1_1_4255 39 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 88 183 (accept_3_5 38 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 88 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 88 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 88 183
  (Polychromatic418967fa.accept_10_6_8_3_1_930 36 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 88 183 (accept_3_5 35 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  88 183 (Polychromatic418967fa.accept_20_14_8_3_1_6011 34 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 88 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 33 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 88 183 (accept_3_5 32 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 88 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 88 183
  (Polychromatic418967fa.accept_12_6_4_3_1_361 30 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 88 183 (accept_3_5 29 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  88 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 28 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 88 183 (Polychromatic418967fa.accept_15_12_13_3_1_1915 27 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 88 183 (accept_3_5 26 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 88 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 88 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 88 183
  (Polychromatic418967fa.accept_7_3_4_1_1_71 24 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 88 183 (accept_3_5 23 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  88 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 22 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 88 183 (Polychromatic418967fa.accept_10_1_8_3_1_947 21 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 88 183 (accept_3_5 20 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 88 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 88 183
  (Polychromatic418967fa.accept_12_6_4_3_1_361 18 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 88 183 (accept_3_5 17 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  88 183 (Polychromatic418967fa.accept_10_6_8_3_1_930 16 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 88 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 15 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 88 183 (accept_3_5 14 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 88 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 88 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 12 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 88 183 (accept_3_5 11 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  88 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 10 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 88 183 (Polychromatic418967fa.accept_13_9_10_1_1_1389 9 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 88 183 (accept_3_5 8 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 88 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 88 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 88 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 6 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 88 183 (accept_3_5 5 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 88
  183 (Polychromatic418967fa.accept_9_4_7_3_1_43 4 88 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 88 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 3 88 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 88 183 (accept_3_5 2 88 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 88 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 88 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 88
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 87 183
  (allA_succ_of_accept 86 87 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 86 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 87 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 85 87 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 87 183 3 28 29 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 87 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 83 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 87 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 82 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 87 183 3 27 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 87 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 80
  87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 87 183
  (Polychromatic418967fa.accept_7_2_3_1_1_10 79 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 87 183 3 26 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 77 87 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 77 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 87 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 76 87 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 87 183 3 25 29 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 87 183
  (Polychromatic418967fa.accept_7_4_3_1_1_87 74 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 87 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 73 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 87 183 3 24 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 87 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 71
  87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 87 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 70 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 87 183 3 23 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 68 87 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 68 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 87 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 67 87 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 87 183 3 22 29 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 87 183
  (Polychromatic418967fa.accept_7_2_3_1_1_10 65 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 87 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 64 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 87 183 3 21 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 87 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 62
  87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 87 183
  (Polychromatic418967fa.accept_7_5_3_1_1_424 61 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 87 183 3 20 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 87 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 59 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 87 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 58 87 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 87 183 3 19 29 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 87 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 56 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 87 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 55 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 87 183 3 18 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 87 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 53
  87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 87 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 52 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 87 183 3 17 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 87 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 50 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 87 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 49 87 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 87 183 3 16 29 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 87 183
  (Polychromatic418967fa.accept_7_5_3_1_1_424 47 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 87 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 46 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 87 183 3 15 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 87 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 44
  87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 87 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 43 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 87 183 3 14 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 87 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 41 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 87 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 40 87 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 87 183 3 13 29 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 87 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 38 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 87 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 37 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 87 183 3 12 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 87 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 35
  87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 87 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 34 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 87 183 3 11 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 87 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 32 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 87 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 31 87 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 87 183 3 10 29 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 87 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 29 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 87 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 28 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 87 183 3 9 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 87 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 26 87 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 87 183
  (Polychromatic418967fa.accept_7_4_3_1_1_87 25 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 87 183 3 8 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 87 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 23 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 87 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 22 87 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 87 183 3 7 29 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 87 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 20 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 87 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 19 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 87 183 3 6 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 87 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 17 87 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 87 183
  (Polychromatic418967fa.accept_7_2_3_1_1_10 16 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 87 183 3 5 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 87 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 14 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 87 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 13 87 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 87 183 3 4 29 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 87 183
  (Polychromatic418967fa.accept_7_4_3_1_1_87 11 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 87 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 10 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 87 183 3 3 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 87 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 8 87 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 87 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 7 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 87 183 3 2 29 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 87 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 5 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 87 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 4 87 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 87 183 3 1 29 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 87 183
  (Polychromatic418967fa.accept_7_2_3_1_1_10 2 87 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 87 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 1 87 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 87
  183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 86 183
  (allA_succ_of_accept 85 86 183 (accept_3_4 85 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84
  86 183 (Polychromatic418967fa.accept_13_6_8_1_1_2913 84 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 86 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 83 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 86 183 (accept_3_4 82 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 86 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 81 86 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 86 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 80 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 86 183 (accept_3_4 79 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78
  86 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 78 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 86 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 77 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 86 183 (accept_3_4 76 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 86 183 (Polychromatic418967fa.accept_22_9_20_7_1_1310 75 86 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 86 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 74 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 86 183 (accept_3_4 73 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72
  86 183 (Polychromatic418967fa.accept_13_7_8_1_1_2145 72 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 86 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 86 183 (accept_3_4 70 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 86 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 86 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 86 183
  (Polychromatic418967fa.accept_10_8_6_3_1_1394 68 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 86 183 (accept_3_4 67 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66
  86 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 66 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 86 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 65 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 86 183 (accept_3_4 64 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 86 183 (Polychromatic418967fa.accept_13_11_8_1_1_3815 63 86 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 86 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 62 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 86 183 (accept_3_4 61 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60
  86 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 60 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 86 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 86 183 (accept_3_4 58 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 86 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 86 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 86 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 56 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 86 183 (accept_3_4 55 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  86 183 (Polychromatic418967fa.accept_12_6_2_3_1_354 54 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 86 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 86 183 (accept_3_4 52 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 86 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 51 86 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 86 183
  (Polychromatic418967fa.accept_13_11_8_1_1_3815 50 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 86 183 (accept_3_4 49 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  86 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 48 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 86 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 86 183 (accept_3_4 46 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 86 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 86 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 86 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 44 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 86 183 (accept_3_4 43 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  86 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 42 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 86 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 86 183 (accept_3_4 40 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 86 183 (Polychromatic418967fa.accept_10_9_6_3_1_545 39 86 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 86 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 38 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 86 183 (accept_3_4 37 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  86 183 (Polychromatic418967fa.accept_14_8_2_1_1_1652 36 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 86 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 86 183 (accept_3_4 34 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 86 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 86 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 86 183
  (Polychromatic418967fa.accept_13_6_8_1_1_2913 32 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 86 183 (accept_3_4 31 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  86 183 (Polychromatic418967fa.accept_12_6_2_3_1_354 30 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 86 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 86 183 (accept_3_4 28 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 86 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 27 86 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 86 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 26 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 86 183 (accept_3_4 25 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  86 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 24 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 86 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 86 183 (accept_3_4 22 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 86 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 86 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 86 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 20 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 86 183 (accept_3_4 19 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  86 183 (Polychromatic418967fa.accept_10_8_6_3_1_1394 18 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 86 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 86 183 (accept_3_4 16 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 86 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 15 86 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 86 183
  (Polychromatic418967fa.accept_15_14_11_3_1_1957 14 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 86 183 (accept_3_4 13 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  86 183 (Polychromatic418967fa.accept_13_12_8_1_1_825 12 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 86 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 86 183 (accept_3_4 10 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 86 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 86 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 86 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 8 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 86 183 (accept_3_4 7 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 86
  183 (Polychromatic418967fa.accept_7_6_2_1_1_214 6 86 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 86 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 86 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 86 183 (accept_3_4 4 86 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 86 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 3 86 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 86 183 (Polychromatic418967fa.accept_9_2_5_3_1_37 2 86
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 86 183 (accept_3_4 1 86 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 86
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 85 183
  (allA_succ_of_accept 84 85 183 (Polychromatic418967fa.accept_13_6_7_1_1_335 84 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 85 183 (accept_3_5 83 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 85 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 82 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 85 183 (Polychromatic418967fa.accept_11_4_8_7_1_819
  81 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 85 183 (accept_3_5 80
  85 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 85 183
  (Polychromatic418967fa.accept_9_7_4_3_1_204 79 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 85 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 78 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 85 183 (accept_3_5 77 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 85 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 85 183 (Polychromatic418967fa.accept_16_11_5_7_1_2395
  75 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 85 183 (accept_3_5 74
  85 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 85 183
  (Polychromatic418967fa.accept_9_1_4_3_1_201 73 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 85 183 (Polychromatic418967fa.accept_10_2_5_3_1_1408 72 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 85 183 (accept_3_5 71 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 85 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 85 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 69
  85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 85 183 (accept_3_5 68 85
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 85 183
  (Polychromatic418967fa.accept_10_7_5_3_1_542 67 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 85 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 85 183 (accept_3_5 65 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 85 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 85 183 (Polychromatic418967fa.accept_13_11_7_1_1_1386
  63 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 85 183 (accept_3_5 62
  85 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 85 183
  (Polychromatic418967fa.accept_9_7_4_3_1_204 61 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 85 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 60 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 85 183 (accept_3_5 59 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 85 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 85 183 (Polychromatic418967fa.accept_10_7_5_3_1_542
  57 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 85 183 (accept_3_5 56
  85 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 85 183
  (Polychromatic418967fa.accept_9_1_4_3_1_201 55 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 85 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 85 183 (accept_3_5 53 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 85 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 85 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 51
  85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 85 183 (accept_3_5 50 85
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 85 183
  (Polychromatic418967fa.accept_21_7_1_15_1_680 49 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 85 183 (Polychromatic418967fa.accept_10_8_5_3_1_543 48 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 85 183 (accept_3_5 47 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 85 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 85 183 (Polychromatic418967fa.accept_12_9_1_3_1_350
  45 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 85 183 (accept_3_5 44
  85 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 85 183
  (Polychromatic418967fa.accept_9_7_4_3_1_204 43 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 85 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 85 183 (accept_3_5 41 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 85 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 85 183 (Polychromatic418967fa.accept_15_9_10_3_1_2845
  39 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 85 183 (accept_3_5 38
  85 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 85 183
  (Polychromatic418967fa.accept_9_1_4_3_1_201 37 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 85 183 (Polychromatic418967fa.accept_15_6_10_3_1_2844 36 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 85 183 (accept_3_5 35 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 85 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 85 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 33
  85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 85 183 (accept_3_5 32 85
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 85 183
  (Polychromatic418967fa.accept_21_10_1_15_1_10541 31 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 85 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 85 183 (accept_3_5 29 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 85 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 85 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 85 183
  (Polychromatic418967fa.accept_10_7_5_3_1_542 27 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 85 183 (accept_3_5 26 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  85 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 25 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 85 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 24 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 85 183 (accept_3_5 23 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 85 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 85 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 85 183
  (Polychromatic418967fa.accept_12_9_1_3_1_350 21 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 85 183 (accept_3_5 20 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  85 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 19 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 85 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 85 183 (accept_3_5 17 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 85 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 85 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 85 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 15 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 85 183 (accept_3_5 14 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  85 183 (Polychromatic418967fa.accept_15_13_10_3_1_1952 13 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 85 183 (Polychromatic418967fa.accept_10_2_5_3_1_1408 12 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 85 183 (accept_3_5 11 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 85 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 85 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 85 183
  (Polychromatic418967fa.accept_12_9_1_3_1_350 9 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 85 183 (accept_3_5 8 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 85
  183 (Polychromatic418967fa.accept_9_7_4_3_1_204 7 85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 85 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 85 183 (accept_3_5 5 85 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 85 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 85 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 85 183 (Polychromatic418967fa.accept_13_3_7_1_1_334 3
  85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 85 183 (accept_3_5 2 85 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 85 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 1
  85 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 85
  183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 84 183
  (allA_succ_of_accept 83 84 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 83 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 84 183 (Polychromatic418967fa.accept_19_6_8_12_1_6271 82 84
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 84 183 3 27 28 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 84 183
  (Polychromatic418967fa.accept_13_2_6_1_1_3807 80 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 84 183 (Polychromatic418967fa.accept_10_9_4_3_1_539 79 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 84 183 3 26 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 84 183 (Polychromatic418967fa.accept_10_7_4_3_1_560 77
  84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 84 183
  (Polychromatic418967fa.accept_16_12_4_7_1_3391 76 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 84 183 3 25 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 74 84 183 (Polychromatic418967fa.accept_13_9_6_1_1_2902 74 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 84 183 (Polychromatic418967fa.accept_13_8_6_1_1_3808 73 84 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 84 183 3 24 28 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 84 183
  (Polychromatic418967fa.accept_17_3_16_13_1_6635 71 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 84 183 (Polychromatic418967fa.accept_13_5_6_1_1_822 70 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 84 183 3 23 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 84 183 (Polychromatic418967fa.accept_13_3_6_1_1_3797
  68 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 84 183
  (Polychromatic418967fa.accept_8_3_4_7_1_475 67 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 84 183 3 22 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 65 84 183 (Polychromatic418967fa.accept_15_5_9_3_1_528 65 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 84 183 (Polychromatic418967fa.accept_19_7_8_12_1_9107 64 84
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 84 183 3 21 28 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 84 183
  (Polychromatic418967fa.accept_16_14_4_7_1_2380 62 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 84 183 (Polychromatic418967fa.accept_13_9_6_1_1_2902 61 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 84 183 3 20 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 84 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 59
  84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 84 183
  (Polychromatic418967fa.accept_15_13_9_3_1_1949 58 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 84 183 3 19 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 56 84 183 (Polychromatic418967fa.accept_16_8_4_7_1_3390 56 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 84 183 (Polychromatic418967fa.accept_13_3_6_1_1_3797 55 84 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 84 183 3 18 28 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 84 183
  (Polychromatic418967fa.accept_15_8_9_3_1_1194 53 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 84 183 (Polychromatic418967fa.accept_22_8_18_7_1_7141 52 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 84 183 3 17 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 84 183 (Polychromatic418967fa.accept_15_5_9_3_1_528 50
  84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 84 183
  (Polychromatic418967fa.accept_10_9_4_3_1_539 49 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 84 183 3 16 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 84 183 (Polychromatic418967fa.accept_10_7_4_3_1_560 47 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 84 183 (Polychromatic418967fa.accept_13_7_6_1_1_368 46 84 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 84 183 3 15 28 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 84 183
  (Polychromatic418967fa.accept_13_5_6_1_1_822 44 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 84 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 43 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 84 183 3 14 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 84 183 (Polychromatic418967fa.accept_13_2_6_1_1_3807
  41 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 84 183
  (Polychromatic418967fa.accept_15_10_9_3_1_1947 40 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 84 183 3 13 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 84 183 (Polychromatic418967fa.accept_15_8_9_3_1_1194 38 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 84 183 (Polychromatic418967fa.accept_10_7_4_3_1_560 37 84 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 84 183 3 12 28 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 84 183
  (Polychromatic418967fa.accept_8_3_4_7_1_475 35 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 84 183 (Polychromatic418967fa.accept_13_8_6_1_1_3808 34 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 84 183 3 11 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 84 183 (Polychromatic418967fa.accept_18_14_12_3_1_5103
  32 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 84 183
  (Polychromatic418967fa.accept_13_5_6_1_1_822 31 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 84 183 3 10 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 84 183 (Polychromatic418967fa.accept_10_9_4_3_1_539 29 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 84 183 (Polychromatic418967fa.accept_13_2_6_1_1_3807 28 84 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 84 183 3 9 28 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 84 183
  (Polychromatic418967fa.accept_17_9_16_13_1_6636 26 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 84 183 (Polychromatic418967fa.accept_15_10_9_3_1_1947 25 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 84 183 3 8 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 84 183 (Polychromatic418967fa.accept_15_8_9_3_1_1194 23 84 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 84 183
  (Polychromatic418967fa.accept_13_9_6_1_1_2902 22 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 84 183 3 7 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 84 183 (Polychromatic418967fa.accept_13_7_6_1_1_368 20 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 84 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 19 84 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 84 183 3 6 28 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 84 183
  (Polychromatic418967fa.accept_10_7_4_3_1_560 17 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 84 183 (Polychromatic418967fa.accept_13_3_6_1_1_3797 16 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 84 183 3 5 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 84 183 (Polychromatic418967fa.accept_16_14_4_7_1_2380 14 84 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 84 183
  (Polychromatic418967fa.accept_15_13_9_3_1_1949 13 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 84 183 3 4 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 84 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 11 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 84 183 (Polychromatic418967fa.accept_15_10_9_3_1_1947 10 84
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 84 183 3 3 28 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 84 183
  (Polychromatic418967fa.accept_13_8_6_1_1_3808 8 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 84 183 (Polychromatic418967fa.accept_10_7_4_3_1_560 7 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 84 183 3 2 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 84 183 (Polychromatic418967fa.accept_13_5_6_1_1_822 5 84 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 84 183
  (Polychromatic418967fa.accept_19_4_8_12_1_4757 4 84 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 84 183 3 1 28 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 84 183 (Polychromatic418967fa.accept_13_2_6_1_1_3807 2 84 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 84 183 (Polychromatic418967fa.accept_18_1_12_3_1_6426 1 84 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 84
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 83 183
  (allA_succ_of_accept 82 83 183 (accept_3_4 82 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81
  83 183 (Polychromatic418967fa.accept_12_9_11_3_1_772 81 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 83 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 80 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 83 183 (accept_3_4 79 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 83 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 78 83 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 83 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 77 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 83 183 (accept_3_4 76 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75
  83 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 75 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 83 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 74 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 83 183 (accept_3_4 73 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 83 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 72 83 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 83 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 71 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 83 183 (accept_3_4 70 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69
  83 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 69 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 83 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 83 183 (accept_3_4 67 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 83 183 (Polychromatic418967fa.accept_26_14_5_1_1_10547 66 83 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 83 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 65 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 83 183 (accept_3_4 64 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63
  83 183 (Polychromatic418967fa.accept_14_7_13_1_1_922 63 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 83 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 62 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 83 183 (accept_3_4 61 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 83 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 60 83 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 83 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 59 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 83 183 (accept_3_4 58 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  83 183 (Polychromatic418967fa.accept_12_9_11_3_1_772 57 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 83 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 83 183 (accept_3_4 55 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 83 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 54 83 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 83 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 53 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 83 183 (accept_3_4 52 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  83 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 51 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 83 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 50 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 83 183 (accept_3_4 49 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 83 183 (Polychromatic418967fa.accept_13_9_5_1_1_1382 48 83 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 83 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 47 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 83 183 (accept_3_4 46 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  83 183 (Polychromatic418967fa.accept_11_1_6_7_1_116 45 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 83 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 83 183 (accept_3_4 43 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 83 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 42 83 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 83 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 41 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 83 183 (accept_3_4 40 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  83 183 (Polychromatic418967fa.accept_15_9_8_3_1_557 39 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 83 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 38 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 83 183 (accept_3_4 37 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 83 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 36 83 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 83 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 35 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 83 183 (accept_3_4 34 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  83 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 33 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 83 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 83 183 (accept_3_4 31 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 83 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 30 83 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 83 183
  (Polychromatic418967fa.accept_13_3_5_1_1_2144 29 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 83 183 (accept_3_4 28 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  83 183 (Polychromatic418967fa.accept_15_12_8_3_1_1995 27 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 83 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 83 183 (accept_3_4 25 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 83 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 24 83 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 83 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 23 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 83 183 (accept_3_4 22 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  83 183 (Polychromatic418967fa.accept_12_9_11_3_1_772 21 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 83 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 83 183 (accept_3_4 19 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 83 183 (Polychromatic418967fa.accept_19_18_7_12_1_6148 18 83 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 83 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 17 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 83 183 (accept_3_4 16 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  83 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 83 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 83 183 (accept_3_4 13 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 83 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 83 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 83 183
  (Polychromatic418967fa.accept_15_11_8_3_1_1943 11 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 83 183 (accept_3_4 10 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  83 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 9 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 83 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 83 183 (accept_3_4 7 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 83 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 6 83 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 83 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 5 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 83 183 (accept_3_4 4 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 83
  183 (Polychromatic418967fa.accept_13_3_5_1_1_2144 3 83 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 83 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 83 183 (accept_3_4 1 83 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 83
  183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 82 183
  (allA_succ_of_accept 81 82 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 81 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 82 183 (accept_3_5 80 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 82 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 79 82 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 82 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 78
  82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 82 183 (accept_3_5 77 82
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 82 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 76 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 82 183 (Polychromatic418967fa.accept_10_5_2_3_1_239 75 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 82 183 (accept_3_5 74 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 82 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 82 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 82 183 (Polychromatic418967fa.accept_15_12_7_3_1_1940
  72 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 82 183 (accept_3_5 71
  82 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 82 183
  (Polychromatic418967fa.accept_9_7_1_3_1_443 70 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 69 82 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 82 183 (accept_3_5 68 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 82 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 82 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 82 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 66
  82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 82 183 (accept_3_5 65 82
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 82 183
  (Polychromatic418967fa.accept_11_9_5_7_1_815 64 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 82 183 (Polychromatic418967fa.accept_31_1_20_28_1_10546 63 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 82 183 (accept_3_5 62 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 82 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 82 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 82 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 60
  82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 82 183 (accept_3_5 59 82
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 82 183
  (Polychromatic418967fa.accept_9_4_1_3_1_190 58 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 82 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 82 183 (accept_3_5 56 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 82 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 82 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 82 183 (Polychromatic418967fa.accept_12_6_10_3_1_1313
  54 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 82 183 (accept_3_5 53
  82 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 82 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 52 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 82 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 51 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 82 183 (accept_3_5 50 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 82 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 82 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 82 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 48
  82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 82 183 (accept_3_5 47 82
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 82 183
  (Polychromatic418967fa.accept_7_4_5_1_1_418 46 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 82 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 82 183 (accept_3_5 44 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 82 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 82 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 82 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 42
  82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 82 183 (accept_3_5 41 82
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 82 183
  (Polychromatic418967fa.accept_9_4_1_3_1_190 40 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 82 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 39 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 82 183 (accept_3_5 38 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 82 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 82 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 82 183 (Polychromatic418967fa.accept_13_10_4_1_1_2142
  36 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 82 183 (accept_3_5 35
  82 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 82 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 34 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 82 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 82 183 (accept_3_5 32 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 82 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 82 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 82 183 (Polychromatic418967fa.accept_12_6_10_3_1_1313
  30 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 82 183 (accept_3_5 29
  82 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 82 183
  (Polychromatic418967fa.accept_16_12_2_7_1_6853 28 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 82 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 27 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 82 183 (accept_3_5 26 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 82 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 82 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 82 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 24
  82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 82 183 (accept_3_5 23 82
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 82 183
  (Polychromatic418967fa.accept_9_4_1_3_1_190 22 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 82 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 82 183 (accept_3_5 20 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 82 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 82 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 82 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 18
  82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 82 183 (accept_3_5 17 82
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 82 183
  (Polychromatic418967fa.accept_9_7_1_3_1_443 16 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 82 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 15 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 82 183 (accept_3_5 14 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 82 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 82 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 82 183 (Polychromatic418967fa.accept_15_12_7_3_1_1940
  12 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 82 183 (accept_3_5 11
  82 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 82 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 10 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 82 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 82 183 (accept_3_5 8 82 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 7 82 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 82 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 82 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 6
  82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 82 183 (accept_3_5 5 82 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 82 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 4
  82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 82 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 3 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 82 183 (accept_3_5 2 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 82
  183 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 82 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 82 183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 81 183
  (allA_succ_of_accept 80 81 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 80 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 81 183 (Polychromatic418967fa.accept_12_7_9_3_1_767 79 81 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 81 183 3 26 27 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 81 183
  (Polychromatic418967fa.accept_12_5_9_3_1_85 77 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 81 183 (Polychromatic418967fa.accept_13_11_3_1_1_1397 76 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 81 183 3 25 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 81 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 74
  81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 81 183
  (Polychromatic418967fa.accept_7_3_4_1_1_71 73 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 81 183 3 24 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 81 183 (Polychromatic418967fa.accept_12_11_9_3_1_792 71 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 81 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 81 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 81 183 3 23 27 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 81 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 68 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 81 183 (Polychromatic418967fa.accept_12_7_9_3_1_767 67 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 81 183 3 22 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 81 183 (Polychromatic418967fa.accept_12_5_9_3_1_85 65
  81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 81 183
  (Polychromatic418967fa.accept_19_7_5_12_1_7756 64 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 81 183 3 21 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 81 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 62 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 81 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 61 81 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 81 183 3 20 27 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 81 183
  (Polychromatic418967fa.accept_7_3_4_1_1_71 59 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 81 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 81 183 3 19 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 81 183 (Polychromatic418967fa.accept_13_4_3_1_1_2898
  56 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 81 183
  (Polychromatic418967fa.accept_12_7_9_3_1_767 55 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 81 183 3 18 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 81 183 (Polychromatic418967fa.accept_12_5_9_3_1_85 53 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 81 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 52 81 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 81 183 3 17 27 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 81 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 50 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 81 183 (Polychromatic418967fa.accept_12_1_9_3_1_370 49 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 81 183 3 16 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 81 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 47
  81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 81 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 46 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 81 183 3 15 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 81 183 (Polychromatic418967fa.accept_13_5_3_1_1_1398 44 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 81 183 (Polychromatic418967fa.accept_12_7_9_3_1_767 43 81 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 81 183 3 14 27 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 81 183
  (Polychromatic418967fa.accept_11_8_4_7_1_1303 41 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 81 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 40 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 81 183 3 13 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 81 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 38
  81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 81 183
  (Polychromatic418967fa.accept_12_1_9_3_1_370 37 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 81 183 3 12 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 81 183 (Polychromatic418967fa.accept_12_11_9_3_1_792 35 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 81 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 81 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 81 183 3 11 27 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 81 183
  (Polychromatic418967fa.accept_10_2_1_3_1_233 32 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 81 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 31 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 81 183 3 10 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 81 183 (Polychromatic418967fa.accept_12_5_9_3_1_85 29
  81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 81 183
  (Polychromatic418967fa.accept_10_8_1_3_1_1374 28 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 81 183 3 9 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 81 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 81 183 (Polychromatic418967fa.accept_11_3_4_7_1_114 25 81 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 81 183 3 8 27 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 81 183
  (Polychromatic418967fa.accept_12_11_9_3_1_792 23 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 81 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 81 183 3 7 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 81 183 (Polychromatic418967fa.accept_13_7_3_1_1_814 20 81 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 81 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 19 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 81 183 3 6 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 81 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 17 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 81 183 (Polychromatic418967fa.accept_15_1_6_3_1_2827 16 81 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 81 183 3 5 27 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 81 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 14 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 81 183 (Polychromatic418967fa.accept_12_1_9_3_1_370 13 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 81 183 3 4 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 81 183 (Polychromatic418967fa.accept_12_11_9_3_1_792 11 81 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 81 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 10 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 81 183 3 3 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 81 183 (Polychromatic418967fa.accept_10_8_1_3_1_1374 8 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 81 183 (Polychromatic418967fa.accept_12_7_9_3_1_767 7 81 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 81 183 3 2 27 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 81 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 5 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 81 183 (Polychromatic418967fa.accept_13_4_3_1_1_2898 4 81 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 81 183 3 1 27 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 81 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 81 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 81 183
  (Polychromatic418967fa.accept_12_1_9_3_1_370 1 81 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 81 183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 80 183
  (allA_succ_of_accept 79 80 183 (accept_3_4 79 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78
  80 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 78 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 80 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 77 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 80 183 (accept_3_4 76 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 80 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 75 80 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 80 183
  (Polychromatic418967fa.accept_7_4_3_1_1_87 74 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 80 183 (accept_3_4 73 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72
  80 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 72 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 80 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 80 183 (accept_3_4 70 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 80 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 69 80 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 80 183
  (Polychromatic418967fa.accept_7_5_3_1_1_424 68 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 80 183 (accept_3_4 67 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66
  80 183 (Polychromatic418967fa.accept_12_6_8_3_1_82 66 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 80 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 65 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 80 183 (accept_3_4 64 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 80 183 (Polychromatic418967fa.accept_18_9_8_3_1_2702 63 80 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 80 183
  (Polychromatic418967fa.accept_15_2_5_3_1_552 62 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 80 183 (accept_3_4 61 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60
  80 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 60 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 80 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 80 183 (accept_3_4 58 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 80 183 (Polychromatic418967fa.accept_25_7_5_8_1_10545 57 80 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 80 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 56 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 80 183 (accept_3_4 55 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  80 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 54 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 80 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 80 183 (accept_3_4 52 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 80 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 51 80 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 80 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 50 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 80 183 (accept_3_4 49 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  80 183 (Polychromatic418967fa.accept_11_4_3_7_1_828 48 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 80 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 80 183 (accept_3_4 46 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 80 183 (Polychromatic418967fa.accept_13_6_2_1_1_2137 45 80 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 80 183
  (Polychromatic418967fa.accept_7_2_3_1_1_10 44 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 80 183 (accept_3_4 43 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  80 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 42 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 80 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 80 183 (accept_3_4 40 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 80 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 39 80 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 80 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 38 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 80 183 (accept_3_4 37 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  80 183 (Polychromatic418967fa.accept_15_6_5_3_1_1988 36 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 80 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 80 183 (accept_3_4 34 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 80 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 33 80 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 80 183
  (Polychromatic418967fa.accept_7_4_3_1_1_87 32 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 80 183 (accept_3_4 31 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  80 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 30 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 80 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 80 183 (accept_3_4 28 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 80 183 (Polychromatic418967fa.accept_18_9_8_3_1_2702 27 80 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 80 183
  (Polychromatic418967fa.accept_7_5_3_1_1_424 26 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 80 183 (accept_3_4 25 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  80 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 24 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 80 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 80 183 (accept_3_4 22 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 80 183 (Polychromatic418967fa.accept_11_10_3_7_1_2564 21 80 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 80 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 20 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 80 183 (accept_3_4 19 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  80 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 18 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 80 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 80 183 (accept_3_4 16 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 80 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 80 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 80 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 14 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 80 183 (accept_3_4 13 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  80 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 12 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 80 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 80 183 (accept_3_4 10 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 80 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 9 80 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 80 183
  (Polychromatic418967fa.accept_15_8_5_3_1_1990 8 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 80 183 (accept_3_4 7 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 80
  183 (Polychromatic418967fa.accept_9_6_8_3_1_183 6 80 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 80 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 80 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 80 183 (accept_3_4 4 80 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 80 183 (Polychromatic418967fa.accept_13_3_2_1_1_2907 3 80 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 80 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 2 80
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 80 183 (accept_3_4 1 80 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 80
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 79 183
  (allA_succ_of_accept 78 79 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 78 79 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 79 183 (accept_3_5 77 79 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 79 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 79 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 79 183 (Polychromatic418967fa.accept_11_9_2_7_1_1298
  75 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 79 183 (accept_3_5 74
  79 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 79 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 73 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 79 183 (Polychromatic418967fa.accept_16_8_15_7_1_5658 72 79 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 79 183 (accept_3_5 71 79 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 79 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 70 79 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 79 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 69
  79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 79 183 (accept_3_5 68 79
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 79 183 (Polychromatic418967fa.accept_9_4_7_3_1_43
  67 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 79 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 66 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 79 183 (accept_3_5 65 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  79 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 79 183 (Polychromatic418967fa.accept_17_12_11_13_1_5378 63 79 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 79 183 (accept_3_5 62 79 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 79 183 (Polychromatic418967fa.accept_15_1_4_3_1_1928 61 79 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 79 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 60 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 79 183 (accept_3_5 59 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  79 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 58 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 79 183 (Polychromatic418967fa.accept_12_9_7_3_1_1309 57 79 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 79 183 (accept_3_5 56 79 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 79 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 55 79 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 79 183
  (Polychromatic418967fa.accept_10_4_9_3_1_1907 54 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 79 183 (accept_3_5 53 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  79 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 79 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 51 79 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 79 183 (accept_3_5 50 79 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 79 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 49 79 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 79 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 48 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 79 183 (accept_3_5 47 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  79 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 79 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 45 79 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 79 183 (accept_3_5 44 79 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 79 183 (Polychromatic418967fa.accept_16_11_15_7_1_5654 43 79 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 79 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 42 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 79 183 (accept_3_5 41 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  79 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 79 183 (Polychromatic418967fa.accept_21_18_16_15_1_2864 39 79 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 79 183 (accept_3_5 38 79 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 79 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 37 79 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 79 183
  (Polychromatic418967fa.accept_10_6_9_3_1_935 36 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 79 183 (accept_3_5 35 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  79 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 79 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 33 79 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 79 183 (accept_3_5 32 79 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 79 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 31 79 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 79 183
  (Polychromatic418967fa.accept_16_14_15_7_1_5655 30 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 79 183 (accept_3_5 29 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  79 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 79 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 27 79 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 79 183 (accept_3_5 26 79 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 79 183 (Polychromatic418967fa.accept_31_25_17_28_1_10544 25 79 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 79 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 24 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 79 183 (accept_3_5 23 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  79 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 79 183 (Polychromatic418967fa.accept_12_9_7_3_1_1309 21 79 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 79 183 (accept_3_5 20 79 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 79 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 19 79 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 79 183
  (Polychromatic418967fa.accept_21_18_16_15_1_2864 18 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 79 183 (accept_3_5 17 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 79 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 79 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 79 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 15 79 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 79 183 (accept_3_5 14 79 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 79 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 13
  79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 79 183
  (Polychromatic418967fa.accept_17_12_11_13_1_5378 12 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 79 183 (accept_3_5 11 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 79 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 79 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 79 183 (Polychromatic418967fa.accept_11_9_2_7_1_1298 9 79 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 79 183 (accept_3_5 8 79 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 79 183 (Polychromatic418967fa.accept_15_7_4_3_1_1930 7
  79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 79 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 6 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 79 183 (accept_3_5 5 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 79
  183 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 79 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 79 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 3 79 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 79 183 (accept_3_5 2 79 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 79 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 1 79 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 79
  183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 78 183
  (allA_succ_of_accept 77 78 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 77 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 78 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 76 78 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 78 183 3 25 26 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 78 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 74 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 78 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 78 183 3 24 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 78 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 71
  78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 78 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 70 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 78 183 3 23 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 68 78 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 68 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 78 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 67 78 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 78 183 3 22 26 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 78 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 65 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 78 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 64 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 78 183 3 21 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 78 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 62
  78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 78 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 61 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 78 183 3 20 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 78 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 59 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 78 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 58 78 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 78 183 3 19 26 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 78 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 56 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 78 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 55 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 78 183 3 18 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 78 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 78
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 78 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 52 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 78 183 3 17 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 78 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 50 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 78 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 78 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 78 183 3 16 26 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 78 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 47 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 78 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 46 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 78 183 3 15 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 78 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 44
  78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 78 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 43 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 78 183 3 14 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 78 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 78 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 40 78 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 78 183 3 13 26 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 78 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 38 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 78 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 78 183 3 12 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 78 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 35
  78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 78 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 34 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 78 183 3 11 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 78 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 32 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 78 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 31 78 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 78 183 3 10 26 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 78 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 29 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 78 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 28 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 78 183 3 9 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 78 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 26 78 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 78 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 25 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 78 183 3 8 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 78 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 23 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 78 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 22 78 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 78 183 3 7 26 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 78 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 20 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 78 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 19 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 78 183 3 6 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 78 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 78 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 78 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 16 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 78 183 3 5 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 78 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 14 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 78 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 78 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 78 183 3 4 26 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 78 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 11 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 78 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 10 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 78 183 3 3 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 78 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 8 78 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 78 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 7 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 78 183 3 2 26 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 78 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 78 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 4 78 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 78 183 3 1 26 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 78 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 2 78 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 78 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 78 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 78
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 77 183
  (allA_succ_of_accept 76 77 183 (accept_3_4 76 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75
  77 183 (Polychromatic418967fa.accept_10_5_7_3_1_561 75 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 77 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 74 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 77 183 (accept_3_4 73 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 77 183 (Polychromatic418967fa.accept_15_12_2_3_1_1146 72 77 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 77 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 71 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 77 183 (accept_3_4 70 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69
  77 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 69 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 77 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 77 183 (accept_3_4 67 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 77 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 77 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 77 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 65 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 77 183 (accept_3_4 64 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63
  77 183 (Polychromatic418967fa.accept_13_11_12_1_1_2154 63 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 77 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 62 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 77 183 (accept_3_4 61 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 77 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 60 77 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 77 183
  (Polychromatic418967fa.accept_15_14_2_3_1_1980 59 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 77 183 (accept_3_4 58 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  77 183 (Polychromatic418967fa.accept_12_9_5_3_1_782 57 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 77 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 77 183 (accept_3_4 55 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 77 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 77 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 77 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 53 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 77 183 (accept_3_4 52 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  77 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 51 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 77 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 50 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 77 183 (accept_3_4 49 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 77 183 (Polychromatic418967fa.accept_14_6_7_1_1_78 48 77 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 77 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 47 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 77 183 (accept_3_4 46 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  77 183 (Polychromatic418967fa.accept_10_5_7_3_1_561 45 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 77 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 77 183 (accept_3_4 43 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 77 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 77 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 77 183
  (Polychromatic418967fa.accept_13_2_12_1_1_343 41 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 77 183 (accept_3_4 40 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  77 183 (Polychromatic418967fa.accept_17_5_9_13_1_1093 39 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 77 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 77 183 (accept_3_4 37 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 77 183 (Polychromatic418967fa.accept_10_6_7_3_1_547 36 77 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 77 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 35 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 77 183 (accept_3_4 34 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  77 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 33 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 77 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 77 183 (accept_3_4 31 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 77 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 77 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 77 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 29 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 77 183 (accept_3_4 28 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  77 183 (Polychromatic418967fa.accept_14_13_7_1_1_1618 27 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 77 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 77 183 (accept_3_4 25 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 77 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 24 77 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 77 183
  (Polychromatic418967fa.accept_19_4_1_12_1_4803 23 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 77 183 (accept_3_4 22 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  77 183 (Polychromatic418967fa.accept_12_9_5_3_1_782 21 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 77 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 77 183 (accept_3_4 19 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 77 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 77 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 77 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 17 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 77 183 (accept_3_4 16 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  77 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 15 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 77 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 77 183 (accept_3_4 13 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 77 183 (Polychromatic418967fa.accept_15_12_2_3_1_1146 12 77 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 77 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 11 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 77 183 (accept_3_4 10 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  77 183 (Polychromatic418967fa.accept_12_9_5_3_1_782 9 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 77 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 77 183 (accept_3_4 7 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 77 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 77 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 77 183
  (Polychromatic418967fa.accept_10_5_7_3_1_561 5 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 77 183 (accept_3_4 4 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 77
  183 (Polychromatic418967fa.accept_21_3_14_15_1_10526 3 77 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 77 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 77 183 (accept_3_4 1 77 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 77 183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 76 183 (allA_succ_of_accept 75 76 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 75 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 76 183 (accept_3_5 74 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 76 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 76 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 76 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 72 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 76 183 (accept_3_5 71 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  76 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 70 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 76 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 69 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 76 183 (accept_3_5 68 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 76 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 76 183
  (Polychromatic418967fa.accept_12_6_4_3_1_361 66 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 76 183 (accept_3_5 65 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  76 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 64 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 76 183 (Polychromatic418967fa.accept_14_7_6_1_1_1656 63 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 76 183 (accept_3_5 62 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 76 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 76 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 60 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 76 183 (accept_3_5 59 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  76 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 58 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 76 183 (Polychromatic418967fa.accept_10_7_6_3_1_927 57 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 76 183 (accept_3_5 56 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 76 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 76 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 54 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 76 183 (accept_3_5 53 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  76 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 52 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 76 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 51 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 76 183 (accept_3_5 50 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 76 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 76 183
  (Polychromatic418967fa.accept_10_8_6_3_1_1394 48 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 76 183 (accept_3_5 47 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  76 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 46 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 76 183 (Polychromatic418967fa.accept_30_15_16_3_1_3855 45 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 76 183 (accept_3_5 44 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 76 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 76 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 76 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 42 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 76 183 (accept_3_5 41 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  76 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 40 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 76 183 (Polychromatic418967fa.accept_10_9_6_3_1_545 39 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 76 183 (accept_3_5 38 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 76 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 76 183
  (Polychromatic418967fa.accept_11_3_10_7_1_129 36 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 76 183 (accept_3_5 35 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  76 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 34 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 76 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 33 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 76 183 (accept_3_5 32 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 76 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 76 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 30 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 76 183 (accept_3_5 29 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  76 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 28 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 76 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 27 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 76 183 (accept_3_5 26 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 76 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 76 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 24 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 76 183 (accept_3_5 23 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  76 183 (Polychromatic418967fa.accept_13_9_11_1_1_1375 22 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 76 183 (Polychromatic418967fa.accept_13_8_11_1_1_3789 21 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 76 183 (accept_3_5 20 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 76 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 76 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 76 183
  (Polychromatic418967fa.accept_10_8_6_3_1_1394 18 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 76 183 (accept_3_5 17 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  76 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 16 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 76 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 15 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 76 183 (accept_3_5 14 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 76 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 76 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 12 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 76 183 (accept_3_5 11 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  76 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 10 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 76 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 9 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 76 183 (accept_3_5 8 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 76 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 76 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 6 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 76 183 (accept_3_5 5 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 76
  183 (Polychromatic418967fa.accept_15_4_1_3_1_1922 4 76 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 76 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 3 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 76 183 (accept_3_5 2 76 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 76 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 76 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 76
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 75 183 (allA_succ_of_accept
  74 75 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 74 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 75 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 73 75 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 75 183 3 24 25 61 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 75 183
  (Polychromatic418967fa.accept_11_5_9_7_1_411 71 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 75 183 (Polychromatic418967fa.accept_17_2_7_13_1_4163 70 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 75 183 3 23 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 75 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 68
  75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 75 183
  (Polychromatic418967fa.accept_7_4_5_1_1_418 67 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 75 183 3 22 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 65 75 183 (Polychromatic418967fa.accept_20_5_15_3_1_4516 65 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 75 183 (Polychromatic418967fa.accept_19_7_18_12_1_3427 64 75
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 75 183 3 21 25 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 75 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 62 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 75 183 (Polychromatic418967fa.accept_13_9_10_1_1_1389 61 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 75 183 3 20 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 75 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 59
  75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 75 183
  (Polychromatic418967fa.accept_10_8_5_3_1_543 58 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 75 183 3 19 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 56 75 183 (Polychromatic418967fa.accept_13_4_10_1_1_1390 56 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 75 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 55 75 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 75 183 3 18 25 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 75 183
  (Polychromatic418967fa.accept_7_4_5_1_1_418 53 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 75 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 52 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 75 183 3 17 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 75 183 (Polychromatic418967fa.accept_13_11_10_1_1_1409
  50 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 75 183
  (Polychromatic418967fa.accept_11_5_9_7_1_411 49 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 75 183 3 16 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 75 183 (Polychromatic418967fa.accept_10_7_5_3_1_542 47 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 75 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 46 75 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 75 183 3 15 25 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 75 183
  (Polychromatic418967fa.accept_8_4_3_7_1_491 44 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 75 183 (Polychromatic418967fa.accept_13_4_10_1_1_1390 43 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 75 183 3 14 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 75 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 41
  75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 75 183
  (Polychromatic418967fa.accept_17_6_7_13_1_3062 40 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 75 183 3 13 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 75 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 38 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 75 183 (Polychromatic418967fa.accept_10_7_5_3_1_542 37 75 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 75 183 3 12 25 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 75 183
  (Polychromatic418967fa.accept_11_2_9_7_1_124 35 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 75 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 34 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 75 183 3 11 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 75 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 32
  75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 75 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 31 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 75 183 3 10 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 75 183 (Polychromatic418967fa.accept_20_9_15_3_1_7470 29 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 75 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 28 75 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 75 183 3 9 25 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 75 183
  (Polychromatic418967fa.accept_19_7_18_12_1_3427 26 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 75 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 25 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 75 183 3 8 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 75 183 (Polychromatic418967fa.accept_17_6_7_13_1_3062 23 75 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 75 183
  (Polychromatic418967fa.accept_10_2_5_3_1_1408 22 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 75 183 3 7 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 75 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 20 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 75 183 (Polychromatic418967fa.accept_16_3_11_7_1_770 19 75 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 75 183 3 6 25 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 75 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 17 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 75 183 (Polychromatic418967fa.accept_11_5_9_7_1_411 16 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 75 183 3 5 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 75 183 (Polychromatic418967fa.accept_21_14_12_15_1_7299 14 75
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 75 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 13 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 75 183 3 4 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 75 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 11 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 75 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 10 75 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 75 183 3 3 25 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 75 183
  (Polychromatic418967fa.accept_10_8_5_3_1_543 8 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 75 183 (Polychromatic418967fa.accept_10_7_5_3_1_542 7 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 75 183 3 2 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 75 183 (Polychromatic418967fa.accept_11_5_9_7_1_411 5 75 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 75 183
  (Polychromatic418967fa.accept_7_4_5_1_1_418 4 75 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 75 183 3 1 25 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 75 183 (Polychromatic418967fa.accept_10_2_5_3_1_1408 2 75 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 75 183 (Polychromatic418967fa.accept_19_1_18_12_1_7755 1 75 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 75
  183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 74 183 (allA_succ_of_accept
  73 74 183 (accept_3_4 73 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 74 183
  (Polychromatic418967fa.accept_19_15_17_12_1_7723 72 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 74 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 74 183 (accept_3_4 70 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 74 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 74 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 74 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 68 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 74 183 (accept_3_4 67 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66
  74 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 66 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 74 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 65 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 74 183 (accept_3_4 64 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 74 183 (Polychromatic418967fa.accept_13_11_9_1_1_1407 63 74 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 74 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 62 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 74 183 (accept_3_4 61 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60
  74 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 60 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 74 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 74 183 (accept_3_4 58 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 74 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 74 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 74 183
  (Polychromatic418967fa.accept_15_11_14_3_1_1965 56 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 74 183 (accept_3_4 55 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  74 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 54 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 74 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 74 183 (accept_3_4 52 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 74 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 51 74 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 74 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 50 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 74 183 (accept_3_4 49 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  74 183 (Polychromatic418967fa.accept_11_4_8_7_1_819 48 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 74 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 74 183 (accept_3_4 46 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 74 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 74 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 74 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 44 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 74 183 (accept_3_4 43 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  74 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 42 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 74 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 74 183 (accept_3_4 40 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 74 183 (Polychromatic418967fa.accept_10_9_4_3_1_539 39 74 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 74 183
  (Polychromatic418967fa.accept_7_3_4_1_1_71 38 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 74 183 (accept_3_4 37 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  74 183 (Polychromatic418967fa.accept_13_10_9_1_1_5609 36 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 74 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 74 183 (accept_3_4 34 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 74 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 74 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 74 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 32 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 74 183 (accept_3_4 31 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  74 183 (Polychromatic418967fa.accept_12_6_2_3_1_354 30 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 74 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 74 183 (accept_3_4 28 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 74 183 (Polychromatic418967fa.accept_10_7_4_3_1_560 27 74 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 74 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 26 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 74 183 (accept_3_4 25 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  74 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 24 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 74 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 74 183 (accept_3_4 22 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 74 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 74 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 74 183
  (Polychromatic418967fa.accept_29_20_16_9_1_10543 20 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 74 183 (accept_3_4 19 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 74 183 (Polychromatic418967fa.accept_12_6_2_3_1_354 18 74 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 74 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 74 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 74 183 (accept_3_4 16 74 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 74 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 15
  74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 74 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 14 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 74 183 (accept_3_4 13 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  74 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 12 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 74 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 74 183 (accept_3_4 10 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 74 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 74 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 74 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 8 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 74 183 (accept_3_4 7 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 74
  183 (Polychromatic418967fa.accept_9_6_2_3_1_771 6 74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 74 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 74 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 74 183 (accept_3_4 4 74 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 74 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 3 74 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 74 183 (Polychromatic418967fa.accept_13_2_9_1_1_67 2
  74 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 74 183 (accept_3_4 1 74 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 74
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 73 183 (allA_succ_of_accept
  72 73 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 72 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 73 183 (accept_3_5 71 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 73 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 73 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 73 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 69 73 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 73 183 (accept_3_5 68 73 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 73 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 67
  73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 73 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 66 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 73 183 (accept_3_5 65 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  73 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 73 183 (Polychromatic418967fa.accept_13_11_8_1_1_3815 63 73 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 73 183 (accept_3_5 62 73 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 73 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 61 73 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 73 183
  (Polychromatic418967fa.accept_7_4_3_1_1_87 60 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 73 183 (accept_3_5 59 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  73 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 73 183 (Polychromatic418967fa.accept_12_9_1_3_1_350 57 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 73 183 (accept_3_5 56 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 73 183 (Polychromatic418967fa.accept_15_10_13_3_1_4816 55 73 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 73 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 54 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 73 183 (accept_3_5 53 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  73 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 73 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 51 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 73 183 (accept_3_5 50 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 73 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 49 73 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 73 183
  (Polychromatic418967fa.accept_13_9_8_1_1_824 48 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 73 183 (accept_3_5 47 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  73 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 73 183 (Polychromatic418967fa.accept_12_9_1_3_1_350 45 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 73 183 (accept_3_5 44 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 73 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 43 73 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 73 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 42 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 73 183 (accept_3_5 41 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  73 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 73 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 39 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 73 183 (accept_3_5 38 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 73 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 37 73 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 73 183
  (Polychromatic418967fa.accept_20_16_13_3_1_5974 36 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 73 183 (accept_3_5 35 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  73 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 73 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 33 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 73 183 (accept_3_5 32 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 73 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 31 73 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 73 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 30 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 73 183 (accept_3_5 29 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  73 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 73 183 (Polychromatic418967fa.accept_15_12_13_3_1_1915 27 73 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 73 183 (accept_3_5 26 73 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 73 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 25 73 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 73 183
  (Polychromatic418967fa.accept_9_6_1_3_1_191 24 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 73 183 (accept_3_5 23 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  73 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 73 183 (Polychromatic418967fa.accept_12_9_1_3_1_350 21 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 73 183 (accept_3_5 20 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 73 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 19 73 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 73 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 18 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 73 183 (accept_3_5 17 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  73 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 73 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 15 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 73 183 (accept_3_5 14 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 73 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 13 73 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 73 183
  (Polychromatic418967fa.accept_7_5_3_1_1_424 12 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 73 183 (accept_3_5 11 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  73 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 73 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 9 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 73 183 (accept_3_5 8 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 73 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 7 73 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 73 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 73 183 (accept_3_5 5 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 73
  183 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 73 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 73 183 (Polychromatic418967fa.accept_16_3_9_7_1_6842 3 73 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 73 183 (accept_3_5 2 73 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 73 183 (Polychromatic418967fa.accept_15_1_13_3_1_2002 1 73 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 73
  183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 72 183 (allA_succ_of_accept 71
  72 183 (Polychromatic418967fa.accept_10_1_2_3_1_1910 71 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 72 183 (Polychromatic418967fa.accept_20_10_12_3_1_6003 70 72 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 72 183 3 23 24 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 72 183
  (Polychromatic418967fa.accept_13_3_7_1_1_334 68 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 72 183 (Polychromatic418967fa.accept_11_1_6_7_1_116 67 72 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 72 183 3 22 24 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 72 183 (Polychromatic418967fa.accept_10_5_2_3_1_239 65
  72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 72 183
  (Polychromatic418967fa.accept_14_8_2_1_1_1652 64 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 72 183 3 21 24 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 72 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 62 72 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 72 183 (Polychromatic418967fa.accept_10_1_2_3_1_1910 61 72 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 72 183 3 20 24 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 72 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 59 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 72 183 (Polychromatic418967fa.accept_13_6_7_1_1_335 58 72 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 72 183 3 19 24 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 72 183 (Polychromatic418967fa.accept_11_1_6_7_1_116 56
  72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 72 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 55 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 72 183 3 18 24 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 72 183 (Polychromatic418967fa.accept_15_8_12_3_1_1912 53 72 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 72 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 52 72 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 72 183 3 17 24 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 72 183
  (Polychromatic418967fa.accept_13_11_7_1_1_1386 50 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 72 183 (Polychromatic418967fa.accept_16_1_8_7_1_3377 49 72 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 72 183 3 16 24 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 72 183 (Polychromatic418967fa.accept_13_8_7_1_1_1385
  47 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 72 183
  (Polychromatic418967fa.accept_19_8_15_12_1_2240 46 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 72 183 3 15 24 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 72 183 (Polychromatic418967fa.accept_16_12_8_7_1_4530 44 72 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 72 183 (Polychromatic418967fa.accept_15_13_12_3_1_1180 43 72
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 72 183 3 14 24 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 72 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 41 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 72 183 (Polychromatic418967fa.accept_21_19_9_15_1_4217 40 72 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 72 183 3 13 24 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 72 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 38
  72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 72 183
  (Polychromatic418967fa.accept_13_11_7_1_1_1386 37 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 72 183 3 12 24 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 72 183 (Polychromatic418967fa.accept_10_5_2_3_1_239 35 72 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 72 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 34 72 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 72 183 3 11 24 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 72 183
  (Polychromatic418967fa.accept_13_6_7_1_1_335 32 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 72 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 31 72 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 72 183 3 10 24 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 72 183 (Polychromatic418967fa.accept_13_3_7_1_1_334 29
  72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 72 183
  (Polychromatic418967fa.accept_15_13_12_3_1_1180 28 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 72 183 3 9 24 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 72 183 (Polychromatic418967fa.accept_17_9_4_13_1_3057 26 72 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 72 183 (Polychromatic418967fa.accept_10_5_2_3_1_239 25 72 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 72 183 3 8 24 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 72 183
  (Polychromatic418967fa.accept_11_1_6_7_1_116 23 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 72 183 (Polychromatic418967fa.accept_14_8_2_1_1_1652 22 72 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 72 183 3 7 24 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 72 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 20 72 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 72 183
  (Polychromatic418967fa.accept_13_6_7_1_1_335 19 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 72 183 3 6 24 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 72 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 17 72 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 72 183 (Polychromatic418967fa.accept_13_3_7_1_1_334 16 72 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 72 183 3 5 24 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 72 183
  (Polychromatic418967fa.accept_17_14_4_13_1_3018 14 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 72 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 13 72 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 72 183 3 4 24 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 72 183 (Polychromatic418967fa.accept_10_1_2_3_1_1910 11 72 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 72 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 10 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 72 183 3 3 24 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 72 183 (Polychromatic418967fa.accept_13_8_7_1_1_1385 8 72 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 72 183 (Polychromatic418967fa.accept_15_7_12_3_1_1137 7 72 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 72 183 3 2 24 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 72 183
  (Polychromatic418967fa.accept_10_5_2_3_1_239 5 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 72 183 (Polychromatic418967fa.accept_16_4_8_7_1_3396 4 72 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 72 183 3 1 24 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 72 183 (Polychromatic418967fa.accept_15_2_12_3_1_1183 2 72 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 72 183
  (Polychromatic418967fa.accept_10_1_2_3_1_1910 1 72 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 72 183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 71 183
  (allA_succ_of_accept 70 71 183 (accept_3_4 70 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69
  71 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 69 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 71 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 71 183 (accept_3_4 67 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 71 183 (Polychromatic418967fa.accept_15_6_11_3_1_1172 66 71 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 71 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 65 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 71 183 (accept_3_4 64 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63
  71 183 (Polychromatic418967fa.accept_19_6_14_12_1_4811 63 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 71 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 62 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 71 183 (accept_3_4 61 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 71 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 60 71 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 71 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 59 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 71 183 (accept_3_4 58 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  71 183 (Polychromatic418967fa.accept_12_9_11_3_1_772 57 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 71 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 71 183 (accept_3_4 55 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 71 183 (Polychromatic418967fa.accept_13_2_6_1_1_3807 54 71 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 71 183
  (Polychromatic418967fa.accept_11_9_5_7_1_815 53 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 71 183 (accept_3_4 52 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  71 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 51 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 71 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 50 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 71 183 (accept_3_4 49 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 71 183 (Polychromatic418967fa.accept_10_8_1_3_1_1374 48 71 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 71 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 47 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 71 183 (accept_3_4 46 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  71 183 (Polychromatic418967fa.accept_12_9_11_3_1_772 45 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 71 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 71 183 (accept_3_4 43 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 71 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 42 71 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 71 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 41 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 71 183 (accept_3_4 40 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  71 183 (Polychromatic418967fa.accept_21_18_8_15_1_5745 39 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 71 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 38 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 71 183 (accept_3_4 37 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 71 183 (Polychromatic418967fa.accept_15_6_11_3_1_1172 36 71 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 71 183
  (Polychromatic418967fa.accept_13_9_6_1_1_2902 35 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 71 183 (accept_3_4 34 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  71 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 33 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 71 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 71 183 (accept_3_4 31 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 71 183 (Polychromatic418967fa.accept_20_10_11_3_1_1977 30 71 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 71 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 29 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 71 183 (accept_3_4 28 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  71 183 (Polychromatic418967fa.accept_17_10_3_13_1_6639 27 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 71 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 71 183 (accept_3_4 25 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 71 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 24 71 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 71 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 23 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 71 183 (accept_3_4 22 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  71 183 (Polychromatic418967fa.accept_12_9_11_3_1_772 21 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 71 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 71 183 (accept_3_4 19 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 71 183 (Polychromatic418967fa.accept_10_8_1_3_1_1374 18 71 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 71 183
  (Polychromatic418967fa.accept_19_17_14_12_1_2263 17 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 71 183 (accept_3_4 16 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 71 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 71 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 71 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 71 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 71 183 (accept_3_4 13 71 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 71 183 (Polychromatic418967fa.accept_10_2_1_3_1_233
  12 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 71 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 11 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 71 183 (accept_3_4 10 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  71 183 (Polychromatic418967fa.accept_11_9_5_7_1_815 9 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 71 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 71 183 (accept_3_4 7 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 71 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 6 71 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 71 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 5 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 71 183 (accept_3_4 4 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 71
  183 (Polychromatic418967fa.accept_13_3_6_1_1_3797 3 71 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 71 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 71 183 (accept_3_4 1 71 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 71 183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 70 183 (allA_succ_of_accept 69 70 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 70 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 70 183 (accept_3_5 68 70 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 70 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 70 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 70 183
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 66 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 70 183 (accept_3_5 65 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  70 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 64 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 70 183 (Polychromatic418967fa.accept_11_8_4_7_1_1303 63 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 70 183 (accept_3_5 62 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 70 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 70 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 70 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 60 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 70 183 (accept_3_5 59 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  70 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 58 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 70 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 70 183 (accept_3_5 56 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 70 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 70 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 70 183
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 54 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 70 183 (accept_3_5 53 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  70 183 (Polychromatic418967fa.accept_11_8_4_7_1_1303 52 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 70 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 51 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 70 183 (accept_3_5 50 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 70 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 70 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 70 183
  (Polychromatic418967fa.accept_13_9_5_1_1_1382 48 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 70 183 (accept_3_5 47 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  70 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 46 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 70 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 70 183 (accept_3_5 44 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 70 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 70 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 70 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 42 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 70 183 (accept_3_5 41 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  70 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 40 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 70 183 (Polychromatic418967fa.accept_15_9_10_3_1_2845 39 70 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 70 183 (accept_3_5 38 70 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 70 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 70 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 70 183
  (Polychromatic418967fa.accept_11_3_4_7_1_114 36 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 70 183 (accept_3_5 35 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  70 183 (Polychromatic418967fa.accept_13_8_5_1_1_1381 34 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 70 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 70 183 (accept_3_5 32 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 70 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 70 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 70 183
  (Polychromatic418967fa.accept_11_8_4_7_1_1303 30 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 70 183 (accept_3_5 29 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  70 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 28 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 70 183 (Polychromatic418967fa.accept_20_7_10_3_1_949 27 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 70 183 (accept_3_5 26 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 70 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 70 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 70 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 24 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 70 183 (accept_3_5 23 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  70 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 22 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 70 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 70 183 (accept_3_5 20 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 70 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 70 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 70 183
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 18 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 70 183 (accept_3_5 17 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  70 183 (Polychromatic418967fa.accept_13_3_5_1_1_2144 16 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 70 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 15 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 70 183 (accept_3_5 14 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 70 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 70 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 70 183
  (Polychromatic418967fa.accept_13_12_5_1_1_1383 12 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 70 183 (accept_3_5 11 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  70 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 10 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 70 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 70 183 (accept_3_5 8 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 70 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 70 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 70 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 6 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 70 183 (accept_3_5 5 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 70
  183 (Polychromatic418967fa.accept_9_4_7_3_1_43 4 70 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 70 183 (Polychromatic418967fa.accept_11_3_4_7_1_114 3 70 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 70 183 (accept_3_5 2 70 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 70 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 70 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 70
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 69 183 (allA_succ_of_accept 68 69
  183 (Polychromatic418967fa.accept_7_5_6_1_1_407 68 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 69 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 67 69 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 69 183 3 22 23 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 69 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 65
  69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 69 183
  (Polychromatic418967fa.accept_9_1_6_3_1_177 64 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 69 183 3 21 23 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 69 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 62 69 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 69 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 61 69 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 69 183 3 20 23 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 69 183
  (Polychromatic418967fa.accept_9_5_6_3_1_40 59 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 69 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 69 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 69 183 3 19 23 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 69 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 56
  69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 69 183
  (Polychromatic418967fa.accept_9_1_6_3_1_177 55 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 69 183 3 18 23 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 69 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 53 69 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 69 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 52 69 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 69 183 3 17 23 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 69 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 50 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 69 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 49 69 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 69 183 3 16 23 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 69 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 47
  69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 69 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 46 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 69 183 3 15 23 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 69 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 44 69 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 69 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 43 69 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 69 183 3 14 23 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 69 183
  (Polychromatic418967fa.accept_9_5_6_3_1_40 41 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 69 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 40 69 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 69 183 3 13 23 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 69 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 38
  69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 69 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 37 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 69 183 3 12 23 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 69 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 35 69 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 69 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 69 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 69 183 3 11 23 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 69 183
  (Polychromatic418967fa.accept_9_5_6_3_1_40 32 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 69 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 31 69 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 69 183 3 10 23 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 69 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 29
  69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 69 183
  (Polychromatic418967fa.accept_9_1_6_3_1_177 28 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 69 183 3 9 23 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 69 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 69 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 69 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 25 69 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 69 183 3 8 23 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 69 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 23 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 69 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 69 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 69 183 3 7 23 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 69 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 20 69 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 69 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 19 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 69 183 3 6 23 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 69 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 17 69 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 69 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 16 69 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 69 183 3 5 23 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 69 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 14 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 69 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 13 69 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 69 183 3 4 23 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 69 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 11 69 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 69 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 10 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 69 183 3 3 23 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 69 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 8 69 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 69 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 7 69 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 69 183 3 2 23 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 69 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 5 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 69 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 4 69 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 69 183 3 1 23 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 69 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 69 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 69 183
  (Polychromatic418967fa.accept_9_1_6_3_1_177 1 69 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 69 183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 68 183
  (allA_succ_of_accept 67 68 183 (accept_3_4 67 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66
  68 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 66 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 68 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 65 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 68 183 (accept_3_4 64 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 68 183 (Polychromatic418967fa.accept_13_11_3_1_1_1397 63 68 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 68 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 62 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 68 183 (accept_3_4 61 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60
  68 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 60 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 68 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 68 183 (accept_3_4 58 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 68 183 (Polychromatic418967fa.accept_13_5_3_1_1_1398 57 68 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 68 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 56 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 68 183 (accept_3_4 55 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  68 183 (Polychromatic418967fa.accept_12_6_8_3_1_82 54 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 68 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 68 183 (accept_3_4 52 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 68 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 51 68 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 68 183
  (Polychromatic418967fa.accept_13_11_3_1_1_1397 50 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 68 183 (accept_3_4 49 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  68 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 48 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 68 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 68 183 (accept_3_4 46 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 68 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 45 68 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 68 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 44 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 68 183 (accept_3_4 43 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  68 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 42 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 68 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 68 183 (accept_3_4 40 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 68 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 39 68 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 68 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 38 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 68 183 (accept_3_4 37 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  68 183 (Polychromatic418967fa.accept_10_6_8_3_1_930 36 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 68 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 68 183 (accept_3_4 34 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 68 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 33 68 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 68 183
  (Polychromatic418967fa.accept_7_4_5_1_1_418 32 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 68 183 (accept_3_4 31 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  68 183 (Polychromatic418967fa.accept_12_6_8_3_1_82 30 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 68 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 68 183 (accept_3_4 28 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 68 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 27 68 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 68 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 26 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 68 183 (accept_3_4 25 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  68 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 24 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 68 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 68 183 (accept_3_4 22 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 68 183 (Polychromatic418967fa.accept_10_1_8_3_1_947 21 68 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 68 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 20 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 68 183 (accept_3_4 19 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  68 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 18 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 68 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 68 183 (accept_3_4 16 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 68 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 15 68 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 68 183
  (Polychromatic418967fa.accept_16_14_4_7_1_2380 14 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 68 183 (accept_3_4 13 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  68 183 (Polychromatic418967fa.accept_15_12_8_3_1_1995 12 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 68 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 68 183 (accept_3_4 10 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 68 183 (Polychromatic418967fa.accept_11_9_2_7_1_1298 9 68 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 68 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 8 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 68 183 (accept_3_4 7 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 68
  183 (Polychromatic418967fa.accept_7_6_5_1_1_416 6 68 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 68 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 68 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 68 183 (accept_3_4 4 68 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 68 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 3 68 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 68 183 (Polychromatic418967fa.accept_9_2_5_3_1_37 2 68
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 68 183 (accept_3_4 1 68 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 68
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 67 183 (allA_succ_of_accept 66 67
  183 (Polychromatic418967fa.accept_7_3_4_1_1_71 66 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 67 183 (accept_3_5 65 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  67 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 67 183 (Polychromatic418967fa.accept_16_15_3_7_1_3389 63 67 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 67 183 (accept_3_5 62 67 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 67 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 61 67 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 67 183
  (Polychromatic418967fa.accept_8_4_3_7_1_491 60 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 67 183 (accept_3_5 59 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  67 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 58 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 67 183 (Polychromatic418967fa.accept_12_9_7_3_1_1309 57 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 67 183 (accept_3_5 56 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 67 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 55 67 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 67 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 54 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 67 183 (accept_3_5 53 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  67 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 67 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 51 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 67 183 (accept_3_5 50 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 67 183 (Polychromatic418967fa.accept_15_4_7_3_1_119 49 67 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 67 183
  (Polychromatic418967fa.accept_13_9_2_1_1_813 48 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 67 183 (accept_3_5 47 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  67 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 67 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 45 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 67 183 (accept_3_5 44 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 67 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 43 67 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 67 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 42 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 67 183 (accept_3_5 41 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  67 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 67 183 (Polychromatic418967fa.accept_11_6_1_7_1_1315 39 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 67 183 (accept_3_5 38 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 67 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 37 67 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 67 183
  (Polychromatic418967fa.accept_8_4_3_7_1_491 36 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 67 183 (accept_3_5 35 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  67 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 67 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 33 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 67 183 (accept_3_5 32 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 67 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 31 67 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 67 183
  (Polychromatic418967fa.accept_18_12_13_3_1_6427 30 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 67 183 (accept_3_5 29 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  67 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 67 183 (Polychromatic418967fa.accept_15_12_7_3_1_1940 27 67 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 67 183 (accept_3_5 26 67 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 67 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 25 67 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 67 183
  (Polychromatic418967fa.accept_7_3_4_1_1_71 24 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 67 183 (accept_3_5 23 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  67 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 67 183 (Polychromatic418967fa.accept_12_9_7_3_1_1309 21 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 67 183 (accept_3_5 20 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 67 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 19 67 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 67 183
  (Polychromatic418967fa.accept_14_4_11_1_1_940 18 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 67 183 (accept_3_5 17 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  67 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 67 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 15 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 67 183 (accept_3_5 14 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 67 183 (Polychromatic418967fa.accept_25_13_17_8_1_8674 13 67 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 67 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 12 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 67 183 (accept_3_5 11 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  67 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 67 183 (Polychromatic418967fa.accept_12_9_7_3_1_1309 9 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 67 183 (accept_3_5 8 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 67 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 7 67 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 67 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 6 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 67 183 (accept_3_5 5 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 67
  183 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 67 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 67 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 3 67 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 67 183 (accept_3_5 2 67 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 67 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 1 67 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 67
  183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 66 183 (allA_succ_of_accept 65 66
  183 (Polychromatic418967fa.accept_4_1_2_3_1_9 65 66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 66 183 (Polychromatic418967fa.accept_12_4_6_3_1_332 64 66 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 66 183 3 21 22 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 66 183 (Polychromatic418967fa.accept_12_2_6_3_1_331 62
  66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 66 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 61 66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 66 183 3 20 22 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 66 183 (Polychromatic418967fa.accept_10_9_6_3_1_545 59 66 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 66 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 58 66 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 66 183 3 19 22 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 66 183
  (Polychromatic418967fa.accept_12_8_6_3_1_366 56 66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 66 183 (Polychromatic418967fa.accept_15_10_6_3_1_1160 55 66 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 66 183 3 18 22 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 66 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 66
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 66 183
  (Polychromatic418967fa.accept_12_4_6_3_1_332 52 66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 66 183 3 17 22 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 50 66 183 (Polychromatic418967fa.accept_12_2_6_3_1_331 50 66 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 66 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 66 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 66 183 3 16 22 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 66 183
  (Polychromatic418967fa.accept_7_5_3_1_1_424 47 66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 66 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 46 66 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 66 183 3 15 22 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 66 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 44
  66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 66 183
  (Polychromatic418967fa.accept_16_11_2_7_1_3374 43 66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 66 183 3 14 22 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 66 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 66 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 66 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 40 66 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 66 183 3 13 22 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 66 183
  (Polychromatic418967fa.accept_10_8_6_3_1_1394 38 66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 66 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 66 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 66 183 3 12 22 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 66 183 (Polychromatic418967fa.accept_15_5_6_3_1_525 35
  66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 66 183
  (Polychromatic418967fa.accept_12_10_6_3_1_786 34 66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 66 183 3 11 22 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 66 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 32 66 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 66 183 (Polychromatic418967fa.accept_15_1_6_3_1_2827 31 66 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 66 183 3 10 22 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 66 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 29 66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 66 183 (Polychromatic418967fa.accept_10_8_6_3_1_1394 28 66 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 66 183 3 9 22 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 66 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 26 66 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 66 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 25 66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 66 183 3 8 22 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 66 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 23 66 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 66 183 (Polychromatic418967fa.accept_12_10_6_3_1_786 22 66 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 66 183 3 7 22 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 66 183
  (Polychromatic418967fa.accept_12_8_6_3_1_366 20 66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 66 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 19 66 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 66 183 3 6 22 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 66 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 66 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 66 183
  (Polychromatic418967fa.accept_7_2_3_1_1_10 16 66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 66 183 3 5 22 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 66 183 (Polychromatic418967fa.accept_12_2_6_3_1_331 14 66 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 66 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 66 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 66 183 3 4 22 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 66 183
  (Polychromatic418967fa.accept_7_4_3_1_1_87 11 66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 66 183 (Polychromatic418967fa.accept_12_10_6_3_1_786 10 66 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 66 183 3 3 22 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 66 183 (Polychromatic418967fa.accept_10_8_6_3_1_1394 8 66 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 66 183
  (Polychromatic418967fa.accept_10_7_6_3_1_927 7 66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 66 183 3 2 22 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 66 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 66 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 66 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 4 66 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 66 183 3 1 22 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 66 183
  (Polychromatic418967fa.accept_7_2_3_1_1_10 2 66 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 66 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 66 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 66 183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 65 183 (allA_succ_of_accept 64 65 183 (accept_3_4 64 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 65 183 (Polychromatic418967fa.accept_19_6_8_12_1_6271 63 65 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 65 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 62 65 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 65 183 (accept_3_4 61 65 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 65 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 60
  65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 65 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 59 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 65 183 (accept_3_4 58 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57
  65 183 (Polychromatic418967fa.accept_10_7_5_3_1_542 57 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 65 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 65 183 (accept_3_4 55 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 65 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 65 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 65 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 53 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 65 183 (accept_3_4 52 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51
  65 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 51 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 65 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 50 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 65 183 (accept_3_4 49 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 65 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 48 65 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 65 183
  (Polychromatic418967fa.accept_10_7_5_3_1_542 47 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 65 183 (accept_3_4 46 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  65 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 45 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 65 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 65 183 (accept_3_4 43 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 65 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 65 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 65 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 41 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 65 183 (accept_3_4 40 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  65 183 (Polychromatic418967fa.accept_15_9_5_3_1_554 39 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 65 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 65 183 (accept_3_4 37 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 65 183 (Polychromatic418967fa.accept_11_3_10_7_1_129 36 65 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 65 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 35 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 65 183 (accept_3_4 34 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  65 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 33 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 65 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 65 183 (accept_3_4 31 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 65 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 65 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 65 183
  (Polychromatic418967fa.accept_19_10_8_12_1_7733 29 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 65 183 (accept_3_4 28 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  65 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 27 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 65 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 65 183 (accept_3_4 25 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 65 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 24 65 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 65 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 23 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 65 183 (accept_3_4 22 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  65 183 (Polychromatic418967fa.accept_12_9_5_3_1_782 21 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 65 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 65 183 (accept_3_4 19 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 65 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 65 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 65 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 17 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 65 183 (accept_3_4 16 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  65 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 65 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 65 183 (accept_3_4 13 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 65 183 (Polychromatic418967fa.accept_10_2_5_3_1_1408 12 65 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 65 183
  (Polychromatic418967fa.accept_19_11_8_12_1_6204 11 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 65 183 (accept_3_4 10 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  65 183 (Polychromatic418967fa.accept_12_9_5_3_1_782 9 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 65 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 65 183 (accept_3_4 7 65 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 65 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 65 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 65 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 5 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 65 183 (accept_3_4 4 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 65
  183 (Polychromatic418967fa.accept_7_3_2_1_1_225 3 65 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 65 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 65 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 65 183 (accept_3_4 1 65 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 65 183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 64 183
  (allA_succ_of_accept 63 64 183 (Polychromatic418967fa.accept_13_11_12_1_1_2154 63 64 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 64 183 (accept_3_5 62 64 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 64 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 64 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 64 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 60
  64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 64 183 (accept_3_5 59 64
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 64 183
  (Polychromatic418967fa.accept_9_4_1_3_1_190 58 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 64 183 (Polychromatic418967fa.accept_10_7_4_3_1_560 57 64 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 64 183 (accept_3_5 56 64 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 64 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 64 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 64 183 (Polychromatic418967fa.accept_12_6_4_3_1_361
  54 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 64 183 (accept_3_5 53
  64 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 64 183
  (Polychromatic418967fa.accept_9_7_1_3_1_443 52 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 64 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 51 64 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 64 183 (accept_3_5 50 64 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 64 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 64 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 64 183 (Polychromatic418967fa.accept_21_6_1_15_1_9016
  48 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 64 183 (accept_3_5 47
  64 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 64 183
  (Polychromatic418967fa.accept_11_2_9_7_1_124 46 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 64 183 (Polychromatic418967fa.accept_21_3_1_15_1_4287 45 64 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 64 183 (accept_3_5 44 64 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 64 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 64 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 64 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 42
  64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 64 183 (accept_3_5 41 64
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 64 183
  (Polychromatic418967fa.accept_9_4_1_3_1_190 40 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 64 183 (Polychromatic418967fa.accept_10_9_4_3_1_539 39 64 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 64 183 (accept_3_5 38 64 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 64 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 64 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 64 183
  (Polychromatic418967fa.accept_22_14_20_7_1_10542 36 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 64 183 (accept_3_5 35 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 64 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 34 64 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 64 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 33 64 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 64 183 (accept_3_5 32 64 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 64 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 31
  64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 64 183
  (Polychromatic418967fa.accept_12_6_4_3_1_361 30 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 64 183 (accept_3_5 29 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  64 183 (Polychromatic418967fa.accept_13_2_12_1_1_343 28 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 64 183 (Polychromatic418967fa.accept_10_7_4_3_1_560 27 64 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 64 183 (accept_3_5 26 64 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 64 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 64 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 64 183
  (Polychromatic418967fa.accept_9_6_1_3_1_191 24 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 64 183 (accept_3_5 23 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  64 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 22 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 64 183 (Polychromatic418967fa.accept_13_8_12_1_1_4662 21 64 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 64 183 (accept_3_5 20 64 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 64 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 64 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 64 183
  (Polychromatic418967fa.accept_12_6_4_3_1_361 18 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 64 183 (accept_3_5 17 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  64 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 16 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 64 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 15 64 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 64 183 (accept_3_5 14 64 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 64 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 64 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 64 183
  (Polychromatic418967fa.accept_21_12_1_15_1_8924 12 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 64 183 (accept_3_5 11 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  64 183 (Polychromatic418967fa.accept_21_10_1_15_1_10541 10 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 64 183 (Polychromatic418967fa.accept_10_9_4_3_1_539 9 64 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 64 183 (accept_3_5 8 64 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 64 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 64 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 64 183
  (Polychromatic418967fa.accept_9_6_1_3_1_191 6 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 64 183 (accept_3_5 5 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 64
  183 (Polychromatic418967fa.accept_9_4_1_3_1_190 4 64 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 64 183 (Polychromatic418967fa.accept_19_3_7_12_1_9105 3 64 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 64 183 (accept_3_5 2 64 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 64 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 64 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 64
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 63 183 (allA_succ_of_accept 62 63 183
  (Polychromatic418967fa.accept_13_10_11_1_1_2152 62 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 63 183 (Polychromatic418967fa.accept_13_9_11_1_1_1375 61 63 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 63 183 3 20 21 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 63 183 (Polychromatic418967fa.accept_11_4_8_7_1_819 59
  63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 63 183
  (Polychromatic418967fa.accept_22_14_19_7_1_10540 58 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 57 63 183 3 19 21 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 56 63 183 (Polychromatic418967fa.accept_16_8_15_7_1_5658 56 63 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 63 183
  (Polychromatic418967fa.accept_13_3_11_1_1_2122 55 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 63 183 3 18 21 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 63 183 (Polychromatic418967fa.accept_19_15_6_12_1_7746 53 63 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 63 183 (Polychromatic418967fa.accept_17_1_12_13_1_448 52 63
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 63 183 3 17 21 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 63 183
  (Polychromatic418967fa.accept_14_8_7_1_1_1615 50 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 63 183 (Polychromatic418967fa.accept_13_10_11_1_1_2152 49 63 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 63 183 3 16 21 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 63 183 (Polychromatic418967fa.accept_13_8_11_1_1_3789
  47 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 63 183
  (Polychromatic418967fa.accept_13_7_11_1_1_2903 46 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 63 183 3 15 21 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 63 183 (Polychromatic418967fa.accept_18_8_9_3_1_2645 44 63 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 63 183 (Polychromatic418967fa.accept_16_11_15_7_1_5654 43 63
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 63 183 3 14 21 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 63 183
  (Polychromatic418967fa.accept_14_13_7_1_1_1618 41 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 63 183 (Polychromatic418967fa.accept_16_8_15_7_1_5658 40 63 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 63 183 3 13 21 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 63 183 (Polychromatic418967fa.accept_13_12_11_1_1_2920
  38 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 63 183
  (Polychromatic418967fa.accept_11_4_8_7_1_819 37 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 63 183 3 12 21 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 63 183 (Polychromatic418967fa.accept_13_9_11_1_1_1375 35 63 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 63 183 (Polychromatic418967fa.accept_13_8_11_1_1_3789 34 63
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 63 183 3 11 21 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 63 183
  (Polychromatic418967fa.accept_18_14_9_3_1_6421 32 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 63 183 (Polychromatic418967fa.accept_18_13_9_3_1_5114 31 63 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 63 183 3 10 21 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 63 183 (Polychromatic418967fa.accept_13_3_11_1_1_2122
  29 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 63 183
  (Polychromatic418967fa.accept_17_11_12_13_1_3030 28 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 27 63 183 3 9 21 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 26 63 183 (Polychromatic418967fa.accept_11_4_8_7_1_819 26 63 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 63 183
  (Polychromatic418967fa.accept_13_12_11_1_1_2920 25 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 63 183 3 8 21 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 63 183 (Polychromatic418967fa.accept_13_10_11_1_1_2152 23 63 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 63 183 (Polychromatic418967fa.accept_13_9_11_1_1_1375 22 63
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 63 183 3 7 21 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 63 183
  (Polychromatic418967fa.accept_13_7_11_1_1_2903 20 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 63 183 (Polychromatic418967fa.accept_16_3_15_7_1_3417 19 63 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 63 183 3 6 21 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 63 183 (Polychromatic418967fa.accept_19_17_6_12_1_7757 17 63
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 63 183
  (Polychromatic418967fa.accept_13_3_11_1_1_2122 16 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 63 183 3 5 21 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 63 183 (Polychromatic418967fa.accept_16_14_15_7_1_5655 14 63 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 63 183 (Polychromatic418967fa.accept_14_13_7_1_1_1618 13 63
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 63 183 3 4 21 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 63 183
  (Polychromatic418967fa.accept_16_11_15_7_1_5654 11 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 63 183 (Polychromatic418967fa.accept_13_10_11_1_1_2152 10 63 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 63 183 3 3 21 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 63 183 (Polychromatic418967fa.accept_13_8_11_1_1_3789 8 63 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 63 183
  (Polychromatic418967fa.accept_13_7_11_1_1_2903 7 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 63 183 3 2 21 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 63 183 (Polychromatic418967fa.accept_23_5_17_22_1_10539 5 63 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 63 183 (Polychromatic418967fa.accept_11_4_8_7_1_819 4 63 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 63 183 3 1 21 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 63 183
  (Polychromatic418967fa.accept_18_2_9_3_1_3825 2 63 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 63 183 (Polychromatic418967fa.accept_17_1_12_13_1_448 1 63 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 63 183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 62 183 (allA_succ_of_accept 61 62 183 (accept_3_4 61 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 62 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 60 62 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 62 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 62 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 62 183 (accept_3_4 58 62 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 62 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 57
  62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 62 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 56 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 62 183 (accept_3_4 55 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54
  62 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 54 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 62 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 62 183 (accept_3_4 52 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 62 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 51 62 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 62 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 50 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 62 183 (accept_3_4 49 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  62 183 (Polychromatic418967fa.accept_13_9_10_1_1_1389 48 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 62 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 62 183 (accept_3_4 46 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 62 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 62 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 62 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 44 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 62 183 (accept_3_4 43 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  62 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 42 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 62 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 62 183 (accept_3_4 40 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 62 183 (Polychromatic418967fa.accept_19_1_5_12_1_6249 39 62 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 62 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 38 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 62 183 (accept_3_4 37 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  62 183 (Polychromatic418967fa.accept_16_4_14_7_1_5641 36 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 62 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 62 183 (accept_3_4 34 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 62 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 62 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 62 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 32 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 62 183 (accept_3_4 31 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  62 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 30 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 62 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 62 183 (accept_3_4 28 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 62 183 (Polychromatic418967fa.accept_15_12_2_3_1_1146 27 62 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 62 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 26 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 62 183 (accept_3_4 25 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  62 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 24 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 62 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 62 183 (accept_3_4 22 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 62 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 62 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 62 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 20 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 62 183 (accept_3_4 19 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  62 183 (Polychromatic418967fa.accept_12_6_2_3_1_354 18 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 62 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 62 183 (accept_3_4 16 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 62 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 62 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 62 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 14 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 62 183 (accept_3_4 13 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  62 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 62 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 62 183 (accept_3_4 10 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 62 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 62 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 62 183
  (Polychromatic418967fa.accept_19_8_5_12_1_10538 8 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 62 183 (accept_3_4 7 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 62
  183 (Polychromatic418967fa.accept_9_6_8_3_1_183 6 62 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 62 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 62 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 62 183 (accept_3_4 4 62 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 62 183 (Polychromatic418967fa.accept_22_3_18_7_1_10537 3 62 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 62 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 2 62
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 62 183 (accept_3_4 1 62 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 62
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 61 183 (allA_succ_of_accept 60 61 183
  (Polychromatic418967fa.accept_7_4_5_1_1_418 60 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 61 183 (accept_3_5 59 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  61 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 61 183 (Polychromatic418967fa.accept_12_9_1_3_1_350 57 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 61 183 (accept_3_5 56 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 61 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 55 61 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 61 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 54 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 61 183 (accept_3_5 53 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  61 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 61 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 51 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 61 183 (accept_3_5 50 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 61 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 49 61 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 61 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 48 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 61 183 (accept_3_5 47 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  61 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 61 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 45 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 61 183 (accept_3_5 44 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 61 183 (Polychromatic418967fa.accept_15_13_1_3_1_1972 43 61 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 61 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 42 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 61 183 (accept_3_5 41 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  61 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 61 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 39 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 61 183 (accept_3_5 38 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 61 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 37 61 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 61 183
  (Polychromatic418967fa.accept_13_10_9_1_1_5609 36 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 61 183 (accept_3_5 35 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  61 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 61 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 33 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 61 183 (accept_3_5 32 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 61 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 31 61 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 61 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 30 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 61 183 (accept_3_5 29 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  61 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 61 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 27 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 61 183 (accept_3_5 26 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 61 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 25 61 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 61 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 24 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 61 183 (accept_3_5 23 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  61 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 61 183 (Polychromatic418967fa.accept_12_9_1_3_1_350 21 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 61 183 (accept_3_5 20 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 61 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 19 61 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 61 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 18 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 61 183 (accept_3_5 17 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  61 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 61 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 15 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 61 183 (accept_3_5 14 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 61 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 13 61 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 61 183
  (Polychromatic418967fa.accept_10_2_1_3_1_233 12 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 61 183 (accept_3_5 11 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  61 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 61 183 (Polychromatic418967fa.accept_12_9_1_3_1_350 9 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 61 183 (accept_3_5 8 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 61 183 (Polychromatic418967fa.accept_19_7_4_12_1_4769 7 61 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 61 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 61 183 (accept_3_5 5 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 61
  183 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 61 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 61 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 3 61 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 61 183 (accept_3_5 2 61 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 61 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 1 61 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 61 183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 60 183 (allA_succ_of_accept 59 60 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 59 60 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 60 183
  (Polychromatic418967fa.accept_9_4_6_3_1_179 58 60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 60 183 3 19 20 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 56 60 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 56 60 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 60 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 55 60 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 60 183 3 18 20 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 60 183
  (Polychromatic418967fa.accept_9_8_6_3_1_457 53 60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 60 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 52 60 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 60 183 3 17 20 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 60 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 50
  60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 60 183
  (Polychromatic418967fa.accept_9_4_6_3_1_179 49 60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 60 183 3 16 20 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 60 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 47 60 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 60 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 46 60 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 60 183 3 15 20 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 60 183
  (Polychromatic418967fa.accept_9_8_6_3_1_457 44 60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 60 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 43 60 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 60 183 3 14 20 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 60 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 41
  60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 60 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 40 60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 60 183 3 13 20 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 60 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 38 60 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 60 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 37 60 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 60 183 3 12 20 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 60 183
  (Polychromatic418967fa.accept_8_3_4_7_1_475 35 60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 60 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 34 60 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 60 183 3 11 20 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 60 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 32
  60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 60 183
  (Polychromatic418967fa.accept_7_3_4_1_1_71 31 60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 60 183 3 10 20 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 60 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 29 60 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 60 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 28 60 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 60 183 3 9 20 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 60 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 26 60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 60 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 25 60 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 60 183 3 8 20 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 60 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 23 60 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 60 183
  (Polychromatic418967fa.accept_9_4_6_3_1_179 22 60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 60 183 3 7 20 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 60 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 20 60 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 60 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 19 60 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 60 183 3 6 20 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 60 183
  (Polychromatic418967fa.accept_7_3_4_1_1_71 17 60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 60 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 16 60 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 60 183 3 5 20 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 60 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 14 60 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 60 183
  (Polychromatic418967fa.accept_9_4_6_3_1_179 13 60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 60 183 3 4 20 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 60 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 11 60 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 60 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 10 60 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 60 183 3 3 20 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 60 183
  (Polychromatic418967fa.accept_9_8_6_3_1_457 8 60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 60 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 7 60 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 60 183 3 2 20 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 60 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 5 60 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 60 183
  (Polychromatic418967fa.accept_9_4_6_3_1_179 4 60 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 60 183 3 1 20 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 60 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 2 60 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 60 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 1 60 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 60
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 59 183 (allA_succ_of_accept 58 59 183
  (accept_3_4 58 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 59 183
  (Polychromatic418967fa.accept_12_9_11_3_1_772 57 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 59 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 59 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 59 183 (accept_3_4 55 59 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 59 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 54 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 59 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 53
  59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 59 183 (accept_3_4 52 59
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 59 183 (Polychromatic418967fa.accept_7_2_3_1_1_10
  51 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 59 183
  (Polychromatic418967fa.accept_6_2_5_3_1_16 50 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 59 183 (accept_3_4 49 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48
  59 183 (Polychromatic418967fa.accept_19_10_2_12_1_6242 48 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 59 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 47 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 59 183 (accept_3_4 46 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 59 183 (Polychromatic418967fa.accept_12_9_11_3_1_772 45 59 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 59 183
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 59 183 (accept_3_4 43 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42
  59 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 42 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 59 183 (Polychromatic418967fa.accept_11_8_4_7_1_1303 41 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 59 183 (accept_3_4 40 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 59 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 39 59 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 59 183
  (Polychromatic418967fa.accept_6_2_5_3_1_16 38 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 59 183 (accept_3_4 37 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  59 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 36 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 59 183 (Polychromatic418967fa.accept_9_8_5_3_1_777 35 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 59 183 (accept_3_4 34 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 59 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 33 59 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 59 183
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 59 183 (accept_3_4 31 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  59 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 30 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 59 183 (Polychromatic418967fa.accept_9_2_5_3_1_37 29 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 59 183 (accept_3_4 28 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 59 183 (Polychromatic418967fa.accept_21_6_17_15_1_2833 27 59 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 59 183
  (Polychromatic418967fa.accept_6_2_5_3_1_16 26 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 59 183 (accept_3_4 25 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  59 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 24 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 59 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 23 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 59 183 (accept_3_4 22 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 59 183 (Polychromatic418967fa.accept_12_9_11_3_1_772 21 59 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 59 183
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 59 183 (accept_3_4 19 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  59 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 18 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 59 183 (Polychromatic418967fa.accept_9_8_5_3_1_777 17 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 59 183 (accept_3_4 16 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 59 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 15 59 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 59 183
  (Polychromatic418967fa.accept_6_2_5_3_1_16 14 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 59 183 (accept_3_4 13 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  59 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 12 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 59 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 11 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 59 183 (accept_3_4 10 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 59 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 9 59 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 59 183
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 59 183 (accept_3_4 7 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 59
  183 (Polychromatic418967fa.accept_9_6_5_3_1_205 6 59 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 59 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 5 59 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 59 183 (accept_3_4 4 59 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 59 183 (Polychromatic418967fa.accept_11_3_4_7_1_114 3 59 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 59 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 59
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 59 183 (accept_3_4 1 59 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 59 183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 58 183 (allA_succ_of_accept 57 58 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 58 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 58 183 (accept_3_5 56 58 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 58 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 58 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 58 183
  (Polychromatic418967fa.accept_11_10_3_7_1_2564 54 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 58 183 (accept_3_5 53 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  58 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 52 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 58 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 51 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 58 183 (accept_3_5 50 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 58 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 58 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 58 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 48 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 58 183 (accept_3_5 47 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  58 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 46 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 58 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 58 183 (accept_3_5 44 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 58 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 58 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 58 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 42 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 58 183 (accept_3_5 41 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  58 183 (Polychromatic418967fa.accept_15_10_13_3_1_4816 40 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 58 183 (Polychromatic418967fa.accept_15_9_13_3_1_535 39 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 58 183 (accept_3_5 38 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 58 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 58 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 58 183
  (Polychromatic418967fa.accept_10_6_8_3_1_930 36 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 58 183 (accept_3_5 35 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  58 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 34 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 58 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 58 183 (accept_3_5 32 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 58 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 58 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 58 183
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 30 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 58 183 (accept_3_5 29 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  58 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 28 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 58 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 27 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 58 183 (accept_3_5 26 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 58 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 58 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 58 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 24 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 58 183 (accept_3_5 23 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  58 183 (Polychromatic418967fa.accept_13_9_6_1_1_2902 22 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 58 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 58 183 (accept_3_5 20 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 58 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 58 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 58 183
  (Polychromatic418967fa.accept_12_6_10_3_1_1313 18 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 58 183 (accept_3_5 17 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  58 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 16 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 58 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 15 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 58 183 (accept_3_5 14 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 58 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 58 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 58 183
  (Polychromatic418967fa.accept_15_12_13_3_1_1915 12 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 58 183 (accept_3_5 11 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  58 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 10 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 58 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 58 183 (accept_3_5 8 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 58 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 58 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 58 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 6 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 58 183 (accept_3_5 5 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 58
  183 (Polychromatic418967fa.accept_11_4_3_7_1_828 4 58 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 58 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 3 58 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 58 183 (accept_3_5 2 58 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 58 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 58 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 58 183))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 57 183 (allA_succ_of_accept 56 57 183 (Polychromatic418967fa.accept_10_6_7_3_1_547 56 57 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 57 183
  (Polychromatic418967fa.accept_10_5_7_3_1_561 55 57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 57 183 3 18 19 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 57 183 (Polychromatic418967fa.accept_11_9_2_7_1_1298 53 57 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 57 183 (Polychromatic418967fa.accept_15_7_12_3_1_1137 52 57
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 57 183 3 17 19 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 57 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 50 57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 57 183 (Polychromatic418967fa.accept_12_1_9_3_1_370 49 57 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 57 183 3 16 19 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 57 183 (Polychromatic418967fa.accept_12_11_9_3_1_792
  47 57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 57 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 46 57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 57 183 3 15 19 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 57 183 (Polychromatic418967fa.accept_10_4_7_3_1_54 44 57 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 57 183 (Polychromatic418967fa.accept_12_7_9_3_1_767 43 57 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 57 183 3 14 19 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 57 183
  (Polychromatic418967fa.accept_12_5_9_3_1_85 41 57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 57 183 (Polychromatic418967fa.accept_16_8_9_7_1_768 40 57 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 57 183 3 13 19 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 57 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 38
  57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 57 183
  (Polychromatic418967fa.accept_12_1_9_3_1_370 37 57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 57 183 3 12 19 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 57 183 (Polychromatic418967fa.accept_10_5_7_3_1_561 35 57 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 57 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 57 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 57 183 3 11 19 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 57 183
  (Polychromatic418967fa.accept_13_6_5_1_1_834 32 57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 57 183 (Polychromatic418967fa.accept_11_9_2_7_1_1298 31 57 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 57 183 3 10 19 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 57 183 (Polychromatic418967fa.accept_12_5_9_3_1_85 29
  57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 57 183
  (Polychromatic418967fa.accept_15_13_12_3_1_1180 28 57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 57 183 3 9 19 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 57 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 57 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 57 183 (Polychromatic418967fa.accept_10_5_7_3_1_561 25 57 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 57 183 3 8 19 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 57 183
  (Polychromatic418967fa.accept_12_11_9_3_1_792 23 57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 57 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 57 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 57 183 3 7 19 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 57 183 (Polychromatic418967fa.accept_11_9_2_7_1_1298 20 57 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 57 183
  (Polychromatic418967fa.accept_12_7_9_3_1_767 19 57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 57 183 3 6 19 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 57 183 (Polychromatic418967fa.accept_12_5_9_3_1_85 17 57 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 57 183 (Polychromatic418967fa.accept_10_6_7_3_1_547 16 57 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 57 183 3 5 19 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 57 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 14 57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 57 183 (Polychromatic418967fa.accept_12_1_9_3_1_370 13 57 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 57 183 3 4 19 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 57 183 (Polychromatic418967fa.accept_12_11_9_3_1_792 11 57 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 57 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 10 57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 57 183 3 3 19 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 57 183 (Polychromatic418967fa.accept_13_8_5_1_1_1381 8 57 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 57 183 (Polychromatic418967fa.accept_12_7_9_3_1_767 7 57 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 57 183 3 2 19 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 57 183
  (Polychromatic418967fa.accept_10_5_7_3_1_561 5 57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 57 183 (Polychromatic418967fa.accept_10_4_7_3_1_54 4 57 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 57 183 3 1 19 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 57 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 57 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 57 183
  (Polychromatic418967fa.accept_12_1_9_3_1_370 1 57 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 57 183))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 56 183 (allA_succ_of_accept 55 56
  183 (accept_3_4 55 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 56 183
  (Polychromatic418967fa.accept_12_6_8_3_1_82 54 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 56 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 56 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 56 183 (accept_3_4 52 56 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 56 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 51 56 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 56 183 (Polychromatic418967fa.accept_9_5_2_3_1_194 50
  56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 56 183 (accept_3_4 49 56
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 56 183
  (Polychromatic418967fa.accept_10_8_6_3_1_1394 48 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 56 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 56 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 56 183 (accept_3_4 46 56 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 56 183 (Polychromatic418967fa.accept_18_9_2_3_1_5082 45 56 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 56 183 (Polychromatic418967fa.accept_9_8_2_3_1_447 44
  56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 56 183 (accept_3_4 43 56
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 56 183
  (Polychromatic418967fa.accept_9_6_2_3_1_771 42 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 56 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 56 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 56 183 (accept_3_4 40 56 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 56 183 (Polychromatic418967fa.accept_10_9_6_3_1_545 39 56 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 56 183 (Polychromatic418967fa.accept_10_8_6_3_1_1394
  38 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 56 183 (accept_3_4 37
  56 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 56 183
  (Polychromatic418967fa.accept_13_10_4_1_1_2142 36 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 56 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 56 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 56 183 (accept_3_4 34 56 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 56 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 33 56 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 56 183 (Polychromatic418967fa.accept_9_5_2_3_1_194 32
  56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 56 183 (accept_3_4 31 56
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 56 183
  (Polychromatic418967fa.accept_12_6_8_3_1_82 30 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 56 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 56 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 56 183 (accept_3_4 28 56 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 56 183 (Polychromatic418967fa.accept_10_7_6_3_1_927 27 56 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 56 183 (Polychromatic418967fa.accept_9_8_2_3_1_447 26
  56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 56 183 (accept_3_4 25 56
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 56 183
  (Polychromatic418967fa.accept_9_6_2_3_1_771 24 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 56 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 56 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 56 183 (accept_3_4 22 56 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 56 183 (Polychromatic418967fa.accept_15_6_11_3_1_1172 21 56 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 56 183
  (Polychromatic418967fa.accept_16_4_8_7_1_3396 20 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 56 183 (accept_3_4 19 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  56 183 (Polychromatic418967fa.accept_10_8_6_3_1_1394 18 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 56 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 56 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 56 183 (accept_3_4 16 56 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 56 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 56 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 56 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 14 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 56 183 (accept_3_4 13 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  56 183 (Polychromatic418967fa.accept_16_12_8_7_1_4530 12 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 56 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 56 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 56 183 (accept_3_4 10 56 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 56 183 (Polychromatic418967fa.accept_10_9_6_3_1_545 9 56 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 56 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 8 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 56 183 (accept_3_4 7 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 56
  183 (Polychromatic418967fa.accept_9_6_2_3_1_771 6 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 56 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 56 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 56 183 (accept_3_4 4 56 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 56 183 (Polychromatic418967fa.accept_13_3_4_1_1_363 3 56 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 56 183 (Polychromatic418967fa.accept_24_2_8_15_1_10536
  2 56 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 56 183 (accept_3_4 1 56
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 56 183))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 55 183 (allA_succ_of_accept 54 55 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 54 55 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 55 183 (accept_3_5 53 55 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 55 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 55 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 55 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 51 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 55 183 (accept_3_5 50 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  55 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 49 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 55 183 (Polychromatic418967fa.accept_10_8_5_3_1_543 48 55 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 55 183 (accept_3_5 47 55 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 55 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 55 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 55 183
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 45 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 55 183 (accept_3_5 44 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  55 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 43 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 55 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 42 55 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 55 183 (accept_3_5 41 55 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 55 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 55 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 55 183
  (Polychromatic418967fa.accept_15_9_10_3_1_2845 39 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 55 183 (accept_3_5 38 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  55 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 37 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 55 183 (Polychromatic418967fa.accept_15_6_10_3_1_2844 36 55 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 55 183 (accept_3_5 35 55 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 55 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 55 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 55 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 33 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 55 183 (accept_3_5 32 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  55 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 31 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 55 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 30 55 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 55 183 (accept_3_5 29 55 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 55 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 55 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 55 183
  (Polychromatic418967fa.accept_10_7_5_3_1_542 27 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 55 183 (accept_3_5 26 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  55 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 25 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 55 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 24 55 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 55 183 (accept_3_5 23 55 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 55 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 55 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 55 183
  (Polychromatic418967fa.accept_12_9_7_3_1_1309 21 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 55 183 (accept_3_5 20 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  55 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 19 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 55 183 (Polychromatic418967fa.accept_10_8_5_3_1_543 18 55 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 55 183 (accept_3_5 17 55 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 55 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 55 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 55 183
  (Polychromatic418967fa.accept_9_6_1_3_1_191 15 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 55 183 (accept_3_5 14 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  55 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 13 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 55 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 55 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 55 183 (accept_3_5 11 55 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 55 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 55 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 55 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 9 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 55 183 (accept_3_5 8 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 55
  183 (Polychromatic418967fa.accept_9_7_1_3_1_443 7 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 55 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 6 55 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 55 183 (accept_3_5 5 55 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 55 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 55 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 55 183 (Polychromatic418967fa.accept_17_3_4_13_1_2030
  3 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 55 183 (accept_3_5 2 55
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 55 183
  (Polychromatic418967fa.accept_22_1_11_7_1_10535 1 55 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 55 183))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 54 183 (allA_succ_of_accept 53 54
  183 (Polychromatic418967fa.accept_4_1_2_3_1_9 53 54 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 54 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 52 54 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 54 183 3 17 18 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 54 183 (Polychromatic418967fa.accept_12_2_6_3_1_331 50
  54 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 54 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 49 54 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 54 183 3 16 18 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 54 183 (Polychromatic418967fa.accept_10_7_4_3_1_560 47 54 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 54 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 46 54 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 54 183 3 15 18 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 54 183
  (Polychromatic418967fa.accept_12_8_6_3_1_366 44 54 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 54 183 (Polychromatic418967fa.accept_15_13_9_3_1_1949 43 54 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 54 183 3 14 18 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 54 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 54
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 54 183
  (Polychromatic418967fa.accept_12_4_6_3_1_332 40 54 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 54 183 3 13 18 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 54 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 38 54 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 54 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 54 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 54 183 3 12 18 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 54 183
  (Polychromatic418967fa.accept_13_9_2_1_1_813 35 54 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 54 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 34 54 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 54 183 3 11 18 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 54 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 32
  54 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 54 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 31 54 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 54 183 3 10 18 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 54 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 54 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 54 183 (Polychromatic418967fa.accept_12_4_6_3_1_332 28 54 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 54 183 3 9 18 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 54 183
  (Polychromatic418967fa.accept_12_2_6_3_1_331 26 54 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 54 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 54 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 54 183 3 8 18 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 54 183 (Polychromatic418967fa.accept_15_8_9_3_1_1194 23 54 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 54 183
  (Polychromatic418967fa.accept_12_10_6_3_1_786 22 54 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 54 183 3 7 18 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 54 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 20 54 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 54 183 (Polychromatic418967fa.accept_10_9_4_3_1_539 19 54 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 54 183 3 6 18 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 54 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 17 54 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 54 183 (Polychromatic418967fa.accept_12_4_6_3_1_332 16 54 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 54 183 3 5 18 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 54 183 (Polychromatic418967fa.accept_11_3_10_7_1_129 14 54 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 54 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 13 54 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 54 183 3 4 18 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 54 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 11 54 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 54 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 10 54 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 54 183 3 3 18 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 54 183
  (Polychromatic418967fa.accept_12_8_6_3_1_366 8 54 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 54 183 (Polychromatic418967fa.accept_10_7_4_3_1_560 7 54 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 54 183 3 2 18 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 54 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 54 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 54 183
  (Polychromatic418967fa.accept_7_4_5_1_1_418 4 54 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 54 183 3 1 18 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 54 183 (Polychromatic418967fa.accept_12_2_6_3_1_331 2 54 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 54 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 54 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 54
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 53 183 (allA_succ_of_accept 52 53 183 (accept_3_4
  52 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 53 183
  (Polychromatic418967fa.accept_9_6_8_3_1_183 51 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 53 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 50 53 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 53 183 (accept_3_4 49 53 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 53 183 (Polychromatic418967fa.accept_20_8_13_3_1_9081 48 53 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 53 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 47 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 53 183 (accept_3_4 46 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  53 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 45 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 53 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 53 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 53 183 (accept_3_4 43 53 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 53 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 53 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 53 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 41 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 53 183 (accept_3_4 40 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  53 183 (Polychromatic418967fa.accept_15_9_8_3_1_557 39 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 53 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 53 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 53 183 (accept_3_4 37 53 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 53 183 (Polychromatic418967fa.accept_19_17_15_12_1_10534 36 53 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 53 183
  (Polychromatic418967fa.accept_11_2_9_7_1_124 35 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 53 183 (accept_3_4 34 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  53 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 33 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 53 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 53 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 53 183 (accept_3_4 31 53 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 53 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 53 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 53 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 29 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 53 183 (accept_3_4 28 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  53 183 (Polychromatic418967fa.accept_11_5_9_7_1_411 27 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 53 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 53 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 53 183 (accept_3_4 25 53 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 53 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 24 53 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 53 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 23 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 53 183 (accept_3_4 22 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  53 183 (Polychromatic418967fa.accept_12_9_5_3_1_782 21 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 53 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 53 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 53 183 (accept_3_4 19 53 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 53 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 53 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 53 183
  (Polychromatic418967fa.accept_7_3_4_1_1_71 17 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 53 183 (accept_3_4 16 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  53 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 53 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 53 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 53 183 (accept_3_4 13 53 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 53 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 12 53 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 53 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 11 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 53 183 (accept_3_4 10 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  53 183 (Polychromatic418967fa.accept_12_9_5_3_1_782 9 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 53 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 53 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 53 183 (accept_3_4 7 53 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 53 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 53 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 53 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 5 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 53 183 (accept_3_4 4 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 53
  183 (Polychromatic418967fa.accept_7_3_4_1_1_71 3 53 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 53 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 53 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 53 183 (accept_3_4 1 53 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 53 183))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 52 183
  (allA_succ_of_accept 51 52 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 51 52 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 52 183 (accept_3_5 50 52 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 52 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 52 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 52 183 (Polychromatic418967fa.accept_11_4_8_7_1_819
  48 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 52 183 (accept_3_5 47
  52 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 52 183
  (Polychromatic418967fa.accept_7_4_3_1_1_87 46 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 52 183 (Polychromatic418967fa.accept_10_5_2_3_1_239 45 52 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 52 183 (accept_3_5 44 52 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 52 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 52 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 52 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 42
  52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 52 183 (accept_3_5 41 52
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 52 183
  (Polychromatic418967fa.accept_7_5_3_1_1_424 40 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 52 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 39 52 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 52 183 (accept_3_5 38 52 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 52 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 52 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 52 183 (Polychromatic418967fa.accept_17_2_1_13_1_6670
  36 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 52 183 (accept_3_5 35
  52 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 52 183
  (Polychromatic418967fa.accept_15_4_7_3_1_119 34 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 52 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 33 52 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 52 183 (accept_3_5 32 52 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 52 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 52 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 52 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 30
  52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 52 183 (accept_3_5 29 52
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 52 183 (Polychromatic418967fa.accept_9_1_7_3_1_41
  28 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 52 183
  (Polychromatic418967fa.accept_8_3_4_7_1_475 27 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 52 183 (accept_3_5 26 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  52 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 52 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 24 52 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 52 183 (accept_3_5 23 52 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 52 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 22 52 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 52 183
  (Polychromatic418967fa.accept_10_1_2_3_1_1910 21 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 52 183 (accept_3_5 20 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  52 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 52 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 18 52 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 52 183 (accept_3_5 17 52 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 52 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 16 52 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 52 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 15 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 52 183 (accept_3_5 14 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  52 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 52 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 12 52 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 52 183 (accept_3_5 11 52 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 52 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 10 52 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 52 183
  (Polychromatic418967fa.accept_7_2_3_1_1_10 9 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 52 183 (accept_3_5 8 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 52
  183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 52 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 6 52 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 52 183 (accept_3_5 5 52 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 52 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 4 52 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 52 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 3
  52 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 52 183 (accept_3_5 2 52 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 52 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 52
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 52
  183)))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 51 183 (allA_succ_of_accept 50 51 183
  (Polychromatic418967fa.accept_9_5_6_3_1_40 50 51 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 51 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 49 51 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 51 183 3 16 17 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 51 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 47
  51 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 51 183
  (Polychromatic418967fa.accept_9_1_6_3_1_177 46 51 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 51 183 3 15 17 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 51 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 44 51 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 51 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 43 51 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 51 183 3 14 17 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 51 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 41 51 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 51 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 40 51 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 51 183 3 13 17 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 51 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 38
  51 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 51 183
  (Polychromatic418967fa.accept_9_1_6_3_1_177 37 51 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 51 183 3 12 17 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 51 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 35 51 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 51 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 34 51 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 51 183 3 11 17 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 51 183
  (Polychromatic418967fa.accept_9_5_6_3_1_40 32 51 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 51 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 31 51 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 51 183 3 10 17 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 51 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 29
  51 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 51 183
  (Polychromatic418967fa.accept_8_4_3_7_1_491 28 51 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 51 183 3 9 17 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 51 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 26 51 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 51 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 25 51 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 51 183 3 8 17 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 51 183
  (Polychromatic418967fa.accept_9_5_6_3_1_40 23 51 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 51 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 22 51 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 51 183 3 7 17 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 51 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 20 51 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 51 183
  (Polychromatic418967fa.accept_9_1_6_3_1_177 19 51 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 51 183 3 6 17 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 51 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 17 51 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 51 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 16 51 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 51 183 3 5 17 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 51 183
  (Polychromatic418967fa.accept_9_5_6_3_1_40 14 51 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 51 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 13 51 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 51 183 3 4 17 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 51 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 11 51 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 51 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 10 51 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 51 183 3 3 17 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 51 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 8 51 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 51 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 7 51 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 51 183 3 2 17 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 51 183
  (Polychromatic418967fa.accept_9_5_6_3_1_40 5 51 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 51 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 4 51 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 51 183 3 1 17 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 51 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 2 51 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 51 183
  (Polychromatic418967fa.accept_9_1_6_3_1_177 1 51 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 51 183))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 50 183 (allA_succ_of_accept 49 50 183
  (accept_3_4 49 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 50 183
  (Polychromatic418967fa.accept_13_9_11_1_1_1375 48 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 50 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 50 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 50 183 (accept_3_4 46 50 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 50 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 50 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 50 183 (Polychromatic418967fa.accept_9_8_5_3_1_777 44
  50 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 50 183 (accept_3_4 43 50
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 50 183
  (Polychromatic418967fa.accept_9_6_5_3_1_205 42 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 50 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 50 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 50 183 (accept_3_4 40 50 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 50 183 (Polychromatic418967fa.accept_15_9_5_3_1_554 39 50 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 50 183 (Polychromatic418967fa.accept_9_2_5_3_1_37 38
  50 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 50 183 (accept_3_4 37 50
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 50 183
  (Polychromatic418967fa.accept_13_10_11_1_1_2152 36 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 50 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 50 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 50 183 (accept_3_4 34 50 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 50 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 50 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 50 183 (Polychromatic418967fa.accept_15_2_5_3_1_552
  32 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 50 183 (accept_3_4 31
  50 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 50 183
  (Polychromatic418967fa.accept_12_6_2_3_1_354 30 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 50 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 50 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 50 183 (accept_3_4 28 50 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 50 183 (Polychromatic418967fa.accept_16_11_2_7_1_3374 27 50 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 50 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 26 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 50 183 (accept_3_4 25 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  50 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 24 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 50 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 50 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 50 183 (accept_3_4 22 50 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 50 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 50 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 50 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 20 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 50 183 (accept_3_4 19 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  50 183 (Polychromatic418967fa.accept_12_6_2_3_1_354 18 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 50 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 50 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 50 183 (accept_3_4 16 50 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 50 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 15 50 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 50 183
  (Polychromatic418967fa.accept_21_14_8_15_1_10533 14 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 50 183 (accept_3_4 13 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 50 183 (Polychromatic418967fa.accept_11_1_6_7_1_116 12 50 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 50 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 50 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 50 183 (accept_3_4 10 50 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 50 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 50
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 50 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 8 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 50 183 (accept_3_4 7 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 50
  183 (Polychromatic418967fa.accept_9_6_5_3_1_205 6 50 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 50 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 50 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 50 183 (accept_3_4 4 50 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 50 183 (Polychromatic418967fa.accept_13_3_11_1_1_2122 3 50 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 50 183 (Polychromatic418967fa.accept_9_2_5_3_1_37 2 50
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 50 183 (accept_3_4 1 50 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 50 183)))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  49 183 (allA_succ_of_accept 48 49 183 (Polychromatic418967fa.accept_13_9_10_1_1_1389 48 49 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 49 183 (accept_3_5 47 49 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 49 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 49 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 49 183
  (Polychromatic418967fa.accept_12_9_1_3_1_350 45 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 49 183 (accept_3_5 44 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  49 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 43 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 49 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 49 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 49 183 (accept_3_5 41 49 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 49 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 49 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 49 183
  (Polychromatic418967fa.accept_17_5_15_13_1_7936 39 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 49 183 (accept_3_5 38 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  49 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 37 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 49 183 (Polychromatic418967fa.accept_10_6_9_3_1_935 36 49 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 49 183 (accept_3_5 35 49 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 49 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 49 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 49 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 33 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 49 183 (accept_3_5 32 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  49 183 (Polychromatic418967fa.accept_11_9_5_7_1_815 31 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 49 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 49 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 49 183 (accept_3_5 29 49 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 49 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 49 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 49 183
  (Polychromatic418967fa.accept_14_13_7_1_1_1618 27 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 49 183 (accept_3_5 26 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  49 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 25 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 49 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 24 49 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 49 183 (accept_3_5 23 49 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 49 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 49 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 49 183
  (Polychromatic418967fa.accept_12_9_1_3_1_350 21 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 49 183 (accept_3_5 20 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  49 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 19 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 49 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 49 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 49 183 (accept_3_5 17 49 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 49 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 49 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 49 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 15 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 49 183 (accept_3_5 14 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  49 183 (Polychromatic418967fa.accept_14_13_7_1_1_1618 13 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 49 183 (Polychromatic418967fa.accept_18_12_13_3_1_6427 12 49 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 49 183 (accept_3_5 11 49 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 49 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 49 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 49 183
  (Polychromatic418967fa.accept_11_9_5_7_1_815 9 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 49 183 (accept_3_5 8 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 49
  183 (Polychromatic418967fa.accept_9_7_4_3_1_204 7 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 49 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 49 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 49 183 (accept_3_5 5 49 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 49 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 49 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 49 183 (Polychromatic418967fa.accept_19_3_11_12_1_9102
  3 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 49 183 (accept_3_5 2 49
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 49 183 (Polychromatic418967fa.accept_9_1_4_3_1_201
  1 49 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 49
  183))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 48 183 (allA_succ_of_accept 47 48 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 47 48 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 48 183 (Polychromatic418967fa.accept_10_6_8_3_1_930 46 48 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 48 183 3 15 16 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 48 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 44
  48 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 48 183
  (Polychromatic418967fa.accept_18_7_12_3_1_804 43 48 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 48 183 3 14 16 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 48 183 (Polychromatic418967fa.accept_10_1_8_3_1_947 41 48 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 48 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 40 48 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 48 183 3 13 16 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 48 183
  (Polychromatic418967fa.accept_17_4_14_13_1_3072 38 48 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 48 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 37 48 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 48 183 3 12 16 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 48 183 (Polychromatic418967fa.accept_10_5_8_3_1_229 35
  48 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 48 183
  (Polychromatic418967fa.accept_13_8_9_1_1_2147 34 48 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 48 183 3 11 16 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 48 183 (Polychromatic418967fa.accept_13_6_9_1_1_5604 32 48 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 48 183 (Polychromatic418967fa.accept_10_1_8_3_1_947 31 48 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 48 183 3 10 16 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 48 183
  (Polychromatic418967fa.accept_21_8_6_15_1_5743 29 48 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 48 183 (Polychromatic418967fa.accept_13_2_9_1_1_67 28 48 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 48 183 3 9 16 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 48 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 26 48 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 48 183
  (Polychromatic418967fa.accept_10_5_8_3_1_229 25 48 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 48 183 3 8 16 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 48 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 23 48 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 48 183 (Polychromatic418967fa.accept_19_3_10_12_1_6217 22 48
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 48 183 3 7 16 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 48 183
  (Polychromatic418967fa.accept_18_2_12_3_1_2707 20 48 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 48 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 19 48 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 48 183 3 6 16 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 48 183 (Polychromatic418967fa.accept_19_17_10_12_1_6157 17 48
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 48 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 16 48 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 48 183 3 5 16 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 48 183 (Polychromatic418967fa.accept_11_3_4_7_1_114 14 48 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 48 183 (Polychromatic418967fa.accept_18_13_12_3_1_3857 13 48
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 48 183 3 4 16 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 48 183
  (Polychromatic418967fa.accept_10_1_8_3_1_947 11 48 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 48 183 (Polychromatic418967fa.accept_13_10_9_1_1_5609 10 48 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 48 183 3 3 16 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 48 183 (Polychromatic418967fa.accept_11_8_4_7_1_1303 8 48 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 48 183
  (Polychromatic418967fa.accept_14_7_6_1_1_1656 7 48 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 48 183 3 2 16 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 48 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 5 48 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 48 183 (Polychromatic418967fa.accept_17_4_14_13_1_3072 4 48 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 48 183 3 1 16 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 48 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 2 48 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 48 183 (Polychromatic418967fa.accept_10_1_8_3_1_947 1 48 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 48 183)))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 47 183
  (allA_succ_of_accept 46 47 183 (accept_3_4 46 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45
  47 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 45 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 47 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 47 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 47 183 (accept_3_4 43 47 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 47 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 42 47 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 47 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 41 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 47 183 (accept_3_4 40 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  47 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 39 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 47 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 38 47 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 47 183 (accept_3_4 37 47 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 47 183 (Polychromatic418967fa.accept_10_6_7_3_1_547 36 47 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 47 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 35 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 47 183 (accept_3_4 34 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  47 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 33 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 47 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 47 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 47 183 (accept_3_4 31 47 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 47 183 (Polychromatic418967fa.accept_16_14_15_7_1_5655 30 47 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 47 183
  (Polychromatic418967fa.accept_15_14_2_3_1_1980 29 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 47 183 (accept_3_4 28 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  47 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 27 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 47 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 47 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 47 183 (accept_3_4 25 47 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 47 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 24 47 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 47 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 23 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 47 183 (accept_3_4 22 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  47 183 (Polychromatic418967fa.accept_11_10_3_7_1_2564 21 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 47 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 47 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 47 183 (accept_3_4 19 47 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 47 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 18 47 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 47 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 17 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 47 183 (accept_3_4 16 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  47 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 47 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 47 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 47 183 (accept_3_4 13 47 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 47 183 (Polychromatic418967fa.accept_13_12_8_1_1_825 12 47 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 47 183
  (Polychromatic418967fa.accept_7_4_5_1_1_418 11 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 47 183 (accept_3_4 10 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  47 183 (Polychromatic418967fa.accept_12_9_11_3_1_772 9 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 47 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 47 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 47 183 (accept_3_4 7 47 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 47 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 6 47 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 47 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 5 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 47 183 (accept_3_4 4 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 47
  183 (Polychromatic418967fa.accept_7_3_5_1_1_72 3 47 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 47 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 47 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 47 183 (accept_3_4 1 47 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 47 183))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 46 183 (allA_succ_of_accept 45
  46 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 46 183 (accept_3_5 44 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 46 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 46 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 46 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 42 46 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 46 183 (accept_3_5 41 46 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 46 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 40
  46 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 46 183
  (Polychromatic418967fa.accept_10_9_6_3_1_545 39 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 46 183 (accept_3_5 38 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  46 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 46 183 (Polychromatic418967fa.accept_15_6_1_3_1_2852 36 46 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 46 183 (accept_3_5 35 46 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 46 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 34 46 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 46 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 33 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 46 183 (accept_3_5 32 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  46 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 46 183 (Polychromatic418967fa.accept_12_6_10_3_1_1313 30 46 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 46 183 (accept_3_5 29 46 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 46 183 (Polychromatic418967fa.accept_10_8_6_3_1_1394 28 46 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 46 183
  (Polychromatic418967fa.accept_10_7_6_3_1_927 27 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 46 183 (accept_3_5 26 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  46 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 46 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 24 46 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 46 183 (accept_3_5 23 46 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 46 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 22 46 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 46 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 46 183 (accept_3_5 20 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  46 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 46 183 (Polychromatic418967fa.accept_10_8_6_3_1_1394 18 46 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 46 183 (accept_3_5 17 46 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 46 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 16 46 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 46 183
  (Polychromatic418967fa.accept_9_6_1_3_1_191 15 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 46 183 (accept_3_5 14 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  46 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 46 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 12 46 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 46 183 (accept_3_5 11 46 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 46 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 10 46 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 46 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 46 183 (accept_3_5 8 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 46
  183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 46 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 46 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 6 46 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 46 183 (accept_3_5 5 46 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 46 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 4 46 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 46 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 3 46
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 46 183 (accept_3_5 2 46 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 46 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 46
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 46
  183)))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 45 183 (allA_succ_of_accept 44 45 183
  (Polychromatic418967fa.accept_7_2_3_1_1_10 44 45 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 45 183 (Polychromatic418967fa.accept_12_7_9_3_1_767 43 45 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 45 183 3 14 15 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 45 183 (Polychromatic418967fa.accept_12_5_9_3_1_85 41
  45 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 45 183
  (Polychromatic418967fa.accept_7_5_3_1_1_424 40 45 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 45 183 3 13 15 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 38 45 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 45 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 45 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 37 45 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 45 183 3 12 15 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 45 183
  (Polychromatic418967fa.accept_12_11_9_3_1_792 35 45 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 45 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 45 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 45 183 3 11 15 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 45 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 32
  45 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 45 183
  (Polychromatic418967fa.accept_12_7_9_3_1_767 31 45 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 45 183 3 10 15 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 45 183 (Polychromatic418967fa.accept_12_5_9_3_1_85 29 45 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 45 183 (Polychromatic418967fa.accept_10_8_5_3_1_543 28 45 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 45 183 3 9 15 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 45 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 26 45 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 45 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 25 45 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 45 183 3 8 15 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 45 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 23 45 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 45 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 22 45 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 45 183 3 7 15 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 45 183 (Polychromatic418967fa.accept_13_7_6_1_1_368 20 45 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 45 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 19 45 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 45 183 3 6 15 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 45 183
  (Polychromatic418967fa.accept_10_7_5_3_1_542 17 45 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 45 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 16 45 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 45 183 3 5 15 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 45 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 45 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 45 183
  (Polychromatic418967fa.accept_12_1_9_3_1_370 13 45 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 45 183 3 4 15 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 45 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 11 45 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 45 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 45 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 45 183 3 3 15 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 45 183
  (Polychromatic418967fa.accept_10_8_5_3_1_543 8 45 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 45 183 (Polychromatic418967fa.accept_10_7_5_3_1_542 7 45 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 45 183 3 2 15 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 45 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 5 45 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 45 183
  (Polychromatic418967fa.accept_7_4_3_1_1_87 4 45 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 45 183 3 1 15 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 45 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 45 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 45 183 (Polychromatic418967fa.accept_12_1_9_3_1_370 1 45 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 45
  183))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 44 183 (allA_succ_of_accept 43 44 183 (accept_3_4 43 44
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 44 183
  (Polychromatic418967fa.accept_9_6_8_3_1_183 42 44 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 44 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 44 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 44 183 (accept_3_4 40 44 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 44 183 (Polychromatic418967fa.accept_10_9_4_3_1_539 39 44 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 44 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 38
  44 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 44 183 (accept_3_4 37 44
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 44 183
  (Polychromatic418967fa.accept_14_8_2_1_1_1652 36 44 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 44 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 44 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 44 183 (accept_3_4 34 44 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 44 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 33 44 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 44 183 (Polychromatic418967fa.accept_9_5_8_3_1_437 32
  44 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 44 183 (accept_3_4 31 44
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 44 183
  (Polychromatic418967fa.accept_12_6_8_3_1_82 30 44 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 44 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 44 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 44 183 (accept_3_4 28 44 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 44 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 27 44 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 44 183
  (Polychromatic418967fa.accept_15_11_14_3_1_1965 26 44 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 44 183 (accept_3_4 25 44 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  44 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 24 44 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 44 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 44 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 44 183 (accept_3_4 22 44 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 44 183 (Polychromatic418967fa.accept_13_8_5_1_1_1381 21 44 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 44 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 20 44 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 44 183 (accept_3_4 19 44 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  44 183 (Polychromatic418967fa.accept_12_6_8_3_1_82 18 44 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 44 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 44 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 44 183 (accept_3_4 16 44 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 44 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 44 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 44 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 14 44 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 44 183 (accept_3_4 13 44 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  44 183 (Polychromatic418967fa.accept_13_12_5_1_1_1383 12 44 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 44 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 44 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 44 183 (accept_3_4 10 44 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 44 183 (Polychromatic418967fa.accept_10_9_4_3_1_539 9 44 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 44 183
  (Polychromatic418967fa.accept_13_8_5_1_1_1381 8 44 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 44 183 (accept_3_4 7 44 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 44
  183 (Polychromatic418967fa.accept_7_6_2_1_1_214 6 44 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 44 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 44 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 44 183 (accept_3_4 4 44 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 44 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 3 44 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 44 183 (Polychromatic418967fa.accept_9_2_8_3_1_181 2
  44 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 44 183 (accept_3_4 1 44 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 44 183)))))))))))))))))))))))))))))))))))))))))))) (allB_succ 43
  183 (allA_succ_of_accept 42 43 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 42 43 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 43 183 (accept_3_5 41 43 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 43 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 43 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 43 183 (Polychromatic418967fa.accept_15_9_13_3_1_535
  39 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 43 183 (accept_3_5 38
  43 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 43 183
  (Polychromatic418967fa.accept_9_1_7_3_1_41 37 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 43 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 36 43 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 43 183 (accept_3_5 35 43 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 43 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 43 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 43 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 33
  43 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 43 183 (accept_3_5 32 43
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 43 183 (Polychromatic418967fa.accept_9_4_7_3_1_43
  31 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 43 183
  (Polychromatic418967fa.accept_18_12_7_3_1_2666 30 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 43 183 (accept_3_5 29 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  43 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 43 183 (Polychromatic418967fa.accept_15_12_13_3_1_1915 27 43 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 43 183 (accept_3_5 26 43 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 43 183 (Polychromatic418967fa.accept_11_3_10_7_1_129 25 43 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 43 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 24 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 43 183 (accept_3_5 23 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  43 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 43 183 (Polychromatic418967fa.accept_12_9_7_3_1_1309 21 43 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 43 183 (accept_3_5 20 43 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 43 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 19 43 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 43 183
  (Polychromatic418967fa.accept_13_5_4_1_1_364 18 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 43 183 (accept_3_5 17 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  43 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 43 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 15 43 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 43 183 (accept_3_5 14 43 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 43 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 13 43 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 43 183
  (Polychromatic418967fa.accept_8_4_3_7_1_491 12 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 43 183 (accept_3_5 11 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  43 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 43 183 (Polychromatic418967fa.accept_12_9_7_3_1_1309 9 43 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 43 183 (accept_3_5 8 43 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 43 183 (Polychromatic418967fa.accept_19_7_5_12_1_7756 7 43 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 43 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 6 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 43 183 (accept_3_5 5 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 43
  183 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 43 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 43 183 (Polychromatic418967fa.accept_11_3_10_7_1_129 3 43 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 43 183 (accept_3_5 2 43 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 43 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 1 43 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 43 183))))))))))))))))))))))))))))))))))))))))))) (allB_succ 42 183
  (allA_succ_of_accept 41 42 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 41 42 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 42 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 40 42 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 42 183 3 13 14 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 42 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 38 42 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 42 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 42 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 42 183 3 12 14 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 42 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 35
  42 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 42 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 34 42 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 42 183 3 11 14 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 42 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 32 42 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 42 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 31 42 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 42 183 3 10 14 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 42 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 29 42 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 42 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 28 42 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 42 183 3 9 14 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 42 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 26 42 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 42 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 25 42 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 42 183 3 8 14 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 42 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 23 42 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 42 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 22 42 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 42 183 3 7 14 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 42 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 20 42 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 42 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 19 42 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 42 183 3 6 14 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 42 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 42 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 42 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 16 42 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 42 183 3 5 14 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 42 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 14 42 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 42 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 42 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 42 183 3 4 14 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 42 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 11 42 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 42 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 10 42 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 42 183 3 3 14 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 42 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 8 42 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 42 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 7 42 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 42 183 3 2 14 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 42 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 42 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 42 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 4 42 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 42 183 3 1 14 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 42 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 2 42 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 42 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 42 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 42 183)))))))))))))))))))))))))))))))))))))))))) (allB_succ 41 183
  (allA_succ_of_accept 40 41 183 (accept_3_4 40 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39
  41 183 (Polychromatic418967fa.accept_21_18_20_15_1_8916 39 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 41 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 38 41 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 41 183 (accept_3_4 37 41 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 41 183 (Polychromatic418967fa.accept_15_6_11_3_1_1172 36 41 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 41 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 35 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 41 183 (accept_3_4 34 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33
  41 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 33 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 41 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 41 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 41 183 (accept_3_4 31 41 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 41 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 41 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 41 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 29 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 41 183 (accept_3_4 28 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  41 183 (Polychromatic418967fa.accept_21_6_20_15_1_10532 27 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 41 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 41 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 41 183 (accept_3_4 25 41 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 41 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 24 41 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 41 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 23 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 41 183 (accept_3_4 22 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  41 183 (Polychromatic418967fa.accept_12_9_5_3_1_782 21 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 41 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 41 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 41 183 (accept_3_4 19 41 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 41 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 41 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 41 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 17 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 41 183 (accept_3_4 16 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  41 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 15 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 41 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 41 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 41 183 (accept_3_4 13 41 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 41 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 41 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 41 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 11 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 41 183 (accept_3_4 10 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  41 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 9 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 41 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 41 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 41 183 (accept_3_4 7 41 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 41 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 41 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 41 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 5 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 41 183 (accept_3_4 4 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 41
  183 (Polychromatic418967fa.accept_13_3_2_1_1_2907 3 41 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 41 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 41 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 41 183 (accept_3_4 1 41 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 41 183))))))))))))))))))))))))))))))))))))))))) (allB_succ 40 183 (allA_succ_of_accept
  39 40 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 39 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 40 183 (accept_3_5 38 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 40 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 40 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 40 183 (Polychromatic418967fa.accept_15_6_10_3_1_2844 36 40
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 40 183 (accept_3_5 35 40 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 40 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 34
  40 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 40 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 33 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 40 183 (accept_3_5 32 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  40 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 40 183 (Polychromatic418967fa.accept_12_6_4_3_1_361 30 40 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 40 183 (accept_3_5 29 40 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 40 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 28 40 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 40 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 27 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 40 183 (accept_3_5 26 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  40 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 40 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 24 40 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 40 183 (accept_3_5 23 40 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 40 183 (Polychromatic418967fa.accept_15_7_10_3_1_2891 22 40 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 40 183
  (Polychromatic418967fa.accept_15_6_10_3_1_2844 21 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 40 183 (accept_3_5 20 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  40 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 40 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 18 40 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 40 183 (accept_3_5 17 40 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 40 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 16 40 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 40 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 15 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 40 183 (accept_3_5 14 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  40 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 40 183 (Polychromatic418967fa.accept_16_12_8_7_1_4530 12 40 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 40 183 (accept_3_5 11 40 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 40 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 10 40 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 40 183
  (Polychromatic418967fa.accept_15_9_10_3_1_2845 9 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 40 183 (accept_3_5 8 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 40
  183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 40 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 40 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 6 40 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 40 183 (accept_3_5 5 40 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 40 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 4 40 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 40 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 3 40
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 40 183 (accept_3_5 2 40 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 40 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 40
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 40
  183)))))))))))))))))))))))))))))))))))))))) (allB_succ 39 183 (allA_succ_of_accept 38 39 183
  (Polychromatic418967fa.accept_7_3_4_1_1_71 38 39 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 39 183 (Polychromatic418967fa.accept_19_18_1_12_1_6235 37 39 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 39 183 3 12 13 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 39 183 (Polychromatic418967fa.accept_15_5_9_3_1_528 35
  39 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 39 183
  (Polychromatic418967fa.accept_10_4_9_3_1_1907 34 39 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 39 183 3 11 13 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 39 183 (Polychromatic418967fa.accept_14_4_11_1_1_940 32 39 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 39 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 31 39 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 39 183 3 10 13 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 39 183
  (Polychromatic418967fa.accept_20_9_19_3_1_10531 29 39 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 39 183 (Polychromatic418967fa.accept_15_13_9_3_1_1949 28 39 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 39 183 3 9 13 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 39 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 26 39 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 39 183
  (Polychromatic418967fa.accept_15_10_9_3_1_1947 25 39 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 39 183 3 8 13 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 39 183 (Polychromatic418967fa.accept_11_1_6_7_1_116 23 39 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 39 183 (Polychromatic418967fa.accept_20_2_19_3_1_10530 22 39
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 39 183 3 7 13 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 39 183
  (Polychromatic418967fa.accept_15_5_9_3_1_528 20 39 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 39 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 19 39 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 39 183 3 6 13 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 39 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 17 39 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 39 183
  (Polychromatic418967fa.accept_10_6_9_3_1_935 16 39 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 39 183 3 5 13 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 39 183 (Polychromatic418967fa.accept_10_4_9_3_1_1907 14 39 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 39 183 (Polychromatic418967fa.accept_15_13_9_3_1_1949 13 39
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 39 183 3 4 13 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 39 183
  (Polychromatic418967fa.accept_19_11_1_12_1_6237 11 39 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 39 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 10 39 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 39 183 3 3 13 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 39 183 (Polychromatic418967fa.accept_15_8_9_3_1_1194 8 39 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 39 183
  (Polychromatic418967fa.accept_19_7_1_12_1_6134 7 39 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 39 183 3 2 13 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 39 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 5 39 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 39 183 (Polychromatic418967fa.accept_10_4_9_3_1_1907 4 39 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 39 183 3 1 13 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 39 183
  (Polychromatic418967fa.accept_19_2_1_12_1_9092 2 39 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 39 183 (Polychromatic418967fa.accept_11_1_6_7_1_116 1 39 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 39 183))))))))))))))))))))))))))))))))))))))) (allB_succ 38 183
  (allA_succ_of_accept 37 38 183 (accept_3_4 37 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36
  38 183 (Polychromatic418967fa.accept_10_6_8_3_1_930 36 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 38 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 38 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 38 183 (accept_3_4 34 38 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 38 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 38 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 38 183
  (Polychromatic418967fa.accept_7_4_3_1_1_87 32 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 38 183 (accept_3_4 31 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30
  38 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 30 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 38 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 38 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 38 183 (accept_3_4 28 38 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 38 183 (Polychromatic418967fa.accept_15_12_8_3_1_1995 27 38 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 38 183
  (Polychromatic418967fa.accept_7_5_3_1_1_424 26 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 38 183 (accept_3_4 25 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  38 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 24 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 38 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 38 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 38 183 (accept_3_4 22 38 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 38 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 38 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 38 183
  (Polychromatic418967fa.accept_11_9_5_7_1_815 20 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 38 183 (accept_3_4 19 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  38 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 18 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 38 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 38 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 38 183 (accept_3_4 16 38 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 38 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 38 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 38 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 14 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 38 183 (accept_3_4 13 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  38 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 12 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 38 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 38 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 38 183 (accept_3_4 10 38 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 38 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 38 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 38 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 8 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 38 183 (accept_3_4 7 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 38
  183 (Polychromatic418967fa.accept_9_6_2_3_1_771 6 38 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 38 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 38 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 38 183 (accept_3_4 4 38 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 38 183 (Polychromatic418967fa.accept_17_3_4_13_1_2030 3 38 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 38 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 2 38
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 38 183 (accept_3_4 1 38 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 38 183)))))))))))))))))))))))))))))))))))))) (allB_succ 37 183
  (allA_succ_of_accept 36 37 183 (Polychromatic418967fa.accept_10_6_7_3_1_547 36 37 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 37 183 (accept_3_5 35 37 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 37 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 37 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 37 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 33
  37 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 37 183 (accept_3_5 32 37
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 37 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 31 37 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 37 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 37 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 37 183 (accept_3_5 29 37 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 37 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 37 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 37 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 27
  37 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 37 183 (accept_3_5 26 37
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 37 183
  (Polychromatic418967fa.accept_9_7_1_3_1_443 25 37 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 37 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 24 37 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 37 183 (accept_3_5 23 37 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 37 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 37 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 37 183 (Polychromatic418967fa.accept_12_9_1_3_1_350
  21 37 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 37 183 (accept_3_5 20
  37 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 37 183
  (Polychromatic418967fa.accept_11_8_4_7_1_1303 19 37 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 37 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 37 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 37 183 (accept_3_5 17 37 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 37 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 37 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 37 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 15
  37 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 37 183 (accept_3_5 14 37
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 37 183
  (Polychromatic418967fa.accept_7_6_2_1_1_214 13 37 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 37 183 (Polychromatic418967fa.accept_13_12_11_1_1_2920 12 37 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 37 183 (accept_3_5 11 37 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 37 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 37 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 37 183 (Polychromatic418967fa.accept_12_9_1_3_1_350 9
  37 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 37 183 (accept_3_5 8 37 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 37 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 7
  37 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 37 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 37 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 37 183 (accept_3_5 5 37 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 37
  183 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 37 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 37 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 3 37 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 37 183 (accept_3_5 2 37 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 37 183 (Polychromatic418967fa.accept_19_1_18_12_1_7755 1 37 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 37 183))))))))))))))))))))))))))))))))))))) (allB_succ 36 183
  (allA_succ_of_accept 35 36 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 35 36 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 36 183 (Polychromatic418967fa.accept_19_15_17_12_1_7723 34 36
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 36 183 3 11 12 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 36 183
  (Polychromatic418967fa.accept_11_10_3_7_1_2564 32 36 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 36 183 (Polychromatic418967fa.accept_15_1_6_3_1_2827 31 36 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 36 183 3 10 12 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 36 183 (Polychromatic418967fa.accept_10_9_6_3_1_545 29
  36 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 36 183
  (Polychromatic418967fa.accept_10_8_6_3_1_1394 28 36 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 36 183 3 9 12 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 36 183 (Polychromatic418967fa.accept_11_4_3_7_1_828 26 36 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 36 183 (Polychromatic418967fa.accept_15_10_6_3_1_1160 25 36
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 36 183 3 8 12 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 36 183
  (Polychromatic418967fa.accept_14_9_8_1_1_2381 23 36 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 36 183 (Polychromatic418967fa.accept_13_9_10_1_1_1389 22 36 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 36 183 3 7 12 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 36 183 (Polychromatic418967fa.accept_15_5_6_3_1_525 20 36 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 36 183
  (Polychromatic418967fa.accept_8_3_4_7_1_475 19 36 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 36 183 3 6 12 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 36 183 (Polychromatic418967fa.accept_10_7_6_3_1_927 17 36 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 36 183 (Polychromatic418967fa.accept_14_2_8_1_1_1647 16 36 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 36 183 3 5 12 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 36 183
  (Polychromatic418967fa.accept_16_14_4_7_1_2380 14 36 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 36 183 (Polychromatic418967fa.accept_16_13_4_7_1_1537 13 36 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 36 183 3 4 12 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 36 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 11 36 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 36 183
  (Polychromatic418967fa.accept_11_10_3_7_1_2564 10 36 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 36 183 3 3 12 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 36 183 (Polychromatic418967fa.accept_10_8_6_3_1_1394 8 36 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 36 183 (Polychromatic418967fa.accept_10_7_6_3_1_927 7 36 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 36 183 3 2 12 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 36 183
  (Polychromatic418967fa.accept_15_5_6_3_1_525 5 36 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 36 183 (Polychromatic418967fa.accept_11_4_3_7_1_828 4 36 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 36 183 3 1 12 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 36 183 (Polychromatic418967fa.accept_14_2_8_1_1_1647 2 36 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 36 183
  (Polychromatic418967fa.accept_15_1_6_3_1_2827 1 36 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 36 183)))))))))))))))))))))))))))))))))))) (allB_succ 35 183 (allA_succ_of_accept 34 35 183 (accept_3_4 34
  35 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 35 183
  (Polychromatic418967fa.accept_9_6_8_3_1_183 33 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 35 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 35 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 35 183 (accept_3_4 31 35 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 35 183 (Polychromatic418967fa.accept_20_10_15_3_1_7387 30 35 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 35 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 29 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 35 183 (accept_3_4 28 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27
  35 183 (Polychromatic418967fa.accept_10_7_5_3_1_542 27 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 35 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 35 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 35 183 (accept_3_4 25 35 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 35 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 24 35 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 35 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 23 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 35 183 (accept_3_4 22 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  35 183 (Polychromatic418967fa.accept_12_9_11_3_1_772 21 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 35 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 35 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 35 183 (accept_3_4 19 35 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 35 183 (Polychromatic418967fa.accept_10_8_5_3_1_543 18 35 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 35 183
  (Polychromatic418967fa.accept_10_7_5_3_1_542 17 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 35 183 (accept_3_4 16 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  35 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 35 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 35 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 35 183 (accept_3_4 13 35 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 35 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 12 35 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 35 183
  (Polychromatic418967fa.accept_9_2_8_3_1_181 11 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 35 183 (accept_3_4 10 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  35 183 (Polychromatic418967fa.accept_11_9_2_7_1_1298 9 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 35 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 35 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 35 183 (accept_3_4 7 35 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 35 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 6 35 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 35 183
  (Polychromatic418967fa.accept_9_5_8_3_1_437 5 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 35 183 (accept_3_4 4 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 35
  183 (Polychromatic418967fa.accept_21_3_14_15_1_10526 3 35 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 35 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 35 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 35 183 (accept_3_4 1 35 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 35 183))))))))))))))))))))))))))))))))))) (allB_succ 34 183 (allA_succ_of_accept 33 34
  183 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 34 183 (accept_3_5 32 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  34 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 34 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 30 34 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 34 183 (accept_3_5 29 34 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 34 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 28 34 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 34 183
  (Polychromatic418967fa.accept_10_7_4_3_1_560 27 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 34 183 (accept_3_5 26 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  34 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 34 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 24 34 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 34 183 (accept_3_5 23 34 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 34 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 22 34 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 34 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 34 183 (accept_3_5 20 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  34 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 34 183 (Polychromatic418967fa.accept_12_6_10_3_1_1313 18 34 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 34 183 (accept_3_5 17 34 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 34 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 16 34 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 34 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 15 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 34 183 (accept_3_5 14 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  34 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 34 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 34 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 34 183 (accept_3_5 11 34 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 34 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 10 34 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 34 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 34 183 (accept_3_5 8 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 34
  183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 34 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 6 34 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 34 183 (accept_3_5 5 34 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 34 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 4 34 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 34 183 (Polychromatic418967fa.accept_19_3_15_12_1_9110
  3 34 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 34 183 (accept_3_5 2 34
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 34 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 1
  34 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 34 183))))))))))))))))))))))))))))))))))
  (allB_succ 33 183 (allA_succ_of_accept 32 33 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 32 33 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 33 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 31 33 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 33 183 3 10 11 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 33 183 (Polychromatic418967fa.accept_9_2_6_3_1_178 29 33 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 33 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 28 33 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 33 183 3 9 11 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 33 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 26 33 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 33 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 25 33 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 33 183 3 8 11 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 33 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 23 33 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 33 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 22 33 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 33 183 3 7 11 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 33 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 20 33 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 33 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 19 33 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 33 183 3 6 11 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 33 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 17 33 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 33 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 16 33 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 33 183 3 5 11 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 33 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 33 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 33 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 13 33 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 33 183 3 4 11 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 33 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 11 33 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 33 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 33 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 33 183 3 3 11 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 33 183
  (Polychromatic418967fa.accept_9_8_6_3_1_457 8 33 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 33 183 (Polychromatic418967fa.accept_9_7_6_3_1_456 7 33 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 33 183 3 2 11 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 33 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 5 33 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 33 183
  (Polychromatic418967fa.accept_7_4_5_1_1_418 4 33 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 33 183 3 1 11 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 33 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 33 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 33 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 1 33 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 33 183)))))))))))))))))))))))))))))))))
  (allB_succ 32 183 (allA_succ_of_accept 31 32 183 (accept_3_4 31 32 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 32 183 (Polychromatic418967fa.accept_12_6_8_3_1_82 30 32 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 32 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 32 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 32 183 (accept_3_4 28 32 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 32 183 (Polychromatic418967fa.accept_15_12_2_3_1_1146
  27 32 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 32 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 26 32 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 32 183 (accept_3_4 25 32 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24
  32 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 24 32 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 32 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 32 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 32 183 (accept_3_4 22 32 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 32 183 (Polychromatic418967fa.accept_10_1_2_3_1_1910 21 32 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 32 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 20 32 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 32 183 (accept_3_4 19 32 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  32 183 (Polychromatic418967fa.accept_12_6_8_3_1_82 18 32 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 32 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 32 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 32 183 (accept_3_4 16 32 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 32 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 15 32 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 32 183
  (Polychromatic418967fa.accept_11_3_10_7_1_129 14 32 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 32 183 (accept_3_4 13 32 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  32 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 12 32 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 32 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 32 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 32 183 (accept_3_4 10 32 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 32 183 (Polychromatic418967fa.accept_13_9_6_1_1_2902 9 32 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 32 183
  (Polychromatic418967fa.accept_9_8_5_3_1_777 8 32 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 32 183 (accept_3_4 7 32 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 32
  183 (Polychromatic418967fa.accept_9_6_5_3_1_205 6 32 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 32 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 32 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 32 183 (accept_3_4 4 32 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 32 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 3 32 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 32 183 (Polychromatic418967fa.accept_9_2_5_3_1_37 2 32
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 32 183 (accept_3_4 1 32 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 32 183)))))))))))))))))))))))))))))))) (allB_succ 31 183
  (allA_succ_of_accept 30 31 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 30 31 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 31 183 (accept_3_5 29 31 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 31 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 31 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 31 183 (Polychromatic418967fa.accept_11_5_9_7_1_411
  27 31 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 31 183 (accept_3_5 26
  31 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 31 183
  (Polychromatic418967fa.accept_7_4_3_1_1_87 25 31 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 31 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 24 31 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 31 183 (accept_3_5 23 31 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 31 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 31 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 31 183 (Polychromatic418967fa.accept_12_9_7_3_1_1309
  21 31 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 31 183 (accept_3_5 20
  31 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 31 183
  (Polychromatic418967fa.accept_7_5_3_1_1_424 19 31 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 31 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 18 31 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 31 183 (accept_3_5 17 31 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 31 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 31 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 31 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 15
  31 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 31 183 (accept_3_5 14 31
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 31 183
  (Polychromatic418967fa.accept_11_2_9_7_1_124 13 31 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 31 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 12 31 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 31 183 (accept_3_5 11 31 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 31 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 31 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 31 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 9 31
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 31 183 (accept_3_5 8 31 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 31 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 7
  31 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 31 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 6 31 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 31 183 (accept_3_5 5 31 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 31
  183 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 31 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 31 183 (Polychromatic418967fa.accept_13_3_5_1_1_2144 3 31 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 31 183 (accept_3_5 2 31 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 31 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 1 31 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 31 183))))))))))))))))))))))))))))))) (allB_succ 30 183
  (allA_succ_of_accept 29 30 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 29 30 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 30 183 (Polychromatic418967fa.accept_12_4_6_3_1_332 28 30 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 30 183 3 9 10 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 30 183
  (Polychromatic418967fa.accept_11_4_8_7_1_819 26 30 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 30 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 30 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 30 183 3 8 10 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 30 183 (Polychromatic418967fa.accept_13_10_4_1_1_2142 23 30 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 30 183
  (Polychromatic418967fa.accept_12_10_6_3_1_786 22 30 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 30 183 3 7 10 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 30 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 20 30 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 30 183 (Polychromatic418967fa.accept_18_1_12_3_1_6426 19 30
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 30 183 3 6 10 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 30 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 17 30 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 30 183 (Polychromatic418967fa.accept_12_4_6_3_1_332 16 30 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 30 183 3 5 10 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 30 183 (Polychromatic418967fa.accept_12_2_6_3_1_331 14 30 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 30 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 13 30 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 30 183 3 4 10 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 30 183 (Polychromatic418967fa.accept_20_11_10_3_1_10529 11 30 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 30 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 10 30 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 30 183 3 3 10 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 30 183
  (Polychromatic418967fa.accept_12_8_6_3_1_366 8 30 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 30 183 (Polychromatic418967fa.accept_18_7_12_3_1_804 7 30 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 30 183 3 2 10 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 30 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 30 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 30 183
  (Polychromatic418967fa.accept_11_4_8_7_1_819 4 30 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 30 183 3 1 10 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 30 183 (Polychromatic418967fa.accept_12_2_6_3_1_331 2 30 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 30 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 30 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 30 183)))))))))))))))))))))))))))))) (allB_succ
  29 183 (allA_succ_of_accept 28 29 183 (accept_3_4 28 29 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 29 183 (Polychromatic418967fa.accept_19_8_10_12_1_10528 27 29 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 29 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 26 29 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 29 183 (accept_3_4 25 29 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 29 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 24
  29 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 29 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 23 29 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 29 183 (accept_3_4 22 29 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21
  29 183 (Polychromatic418967fa.accept_12_9_5_3_1_782 21 29 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 29 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 29 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 29 183 (accept_3_4 19 29 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 29 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 29 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 29 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 17 29 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 29 183 (accept_3_4 16 29 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  29 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 29 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 29 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 29 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 29 183 (accept_3_4 13 29 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 29 183 (Polychromatic418967fa.accept_20_12_9_3_1_5999 12 29 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 29 183
  (Polychromatic418967fa.accept_13_11_3_1_1_1397 11 29 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 29 183 (accept_3_4 10 29 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  29 183 (Polychromatic418967fa.accept_12_9_5_3_1_782 9 29 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 29 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 29 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 29 183 (accept_3_4 7 29 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 29 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 29 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 29 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 5 29 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 29 183 (accept_3_4 4 29 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 29
  183 (Polychromatic418967fa.accept_19_3_10_12_1_6217 3 29 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 29 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 29 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 29 183 (accept_3_4 1 29 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 29 183))))))))))))))))))))))))))))) (allB_succ 28 183 (allA_succ_of_accept 27 28 183
  (Polychromatic418967fa.accept_8_3_4_7_1_475 27 28 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 28 183 (accept_3_5 26 28 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  28 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 28 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 28 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 24 28 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 28 183 (accept_3_5 23 28 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 28 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 22 28 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 28 183
  (Polychromatic418967fa.accept_10_1_8_3_1_947 21 28 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 28 183 (accept_3_5 20 28 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  28 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 28 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 28 183 (Polychromatic418967fa.accept_12_6_4_3_1_361 18 28 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 28 183 (accept_3_5 17 28 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 28 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 16 28 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 28 183
  (Polychromatic418967fa.accept_9_6_1_3_1_191 15 28 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 28 183 (accept_3_5 14 28 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  28 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 28 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 28 183 (Polychromatic418967fa.accept_11_1_6_7_1_116 12 28 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 28 183 (accept_3_5 11 28 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 28 183 (Polychromatic418967fa.accept_15_10_13_3_1_4816 10 28 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 28 183
  (Polychromatic418967fa.accept_13_9_2_1_1_813 9 28 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 28 183 (accept_3_5 8 28 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 28
  183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 28 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 28 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 6 28 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 28 183 (accept_3_5 5 28 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 28 183 (Polychromatic418967fa.accept_9_4_1_3_1_190 4 28 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 28 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 3
  28 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 28 183 (accept_3_5 2 28 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 28 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 28
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 28 183))))))))))))))))))))))))))))
  (allB_succ 27 183 (allA_succ_of_accept 26 27 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 26 27 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 27 183
  (Polychromatic418967fa.accept_10_5_7_3_1_561 25 27 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 27 183 3 8 9 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 27 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 23 27 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 27 183 (Polychromatic418967fa.accept_15_7_12_3_1_1137 22 27
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 27 183 3 7 9 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 27 183
  (Polychromatic418967fa.accept_8_4_3_7_1_491 20 27 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 27 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 19 27 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 27 183 3 6 9 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 27 183 (Polychromatic418967fa.accept_15_2_12_3_1_1183 17 27 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 27 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 16 27 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 27 183 3 5 9 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 27 183 (Polychromatic418967fa.accept_10_4_7_3_1_54 14 27 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 27 183 (Polychromatic418967fa.accept_15_13_12_3_1_1180 13 27
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 27 183 3 4 9 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 27 183
  (Polychromatic418967fa.accept_19_11_8_12_1_6204 11 27 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 27 183 (Polychromatic418967fa.accept_19_10_8_12_1_7733 10 27 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 27 183 3 3 9 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 27 183 (Polychromatic418967fa.accept_15_8_12_3_1_1912 8 27 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 27 183
  (Polychromatic418967fa.accept_14_7_13_1_1_922 7 27 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 27 183 3 2 9 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 27 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 5 27 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 27 183 (Polychromatic418967fa.accept_8_4_3_7_1_491 4 27 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 27 183 3 1 9 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 27 183
  (Polychromatic418967fa.accept_7_2_6_1_1_73 2 27 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 27 183 (Polychromatic418967fa.accept_18_1_9_3_1_2672 1 27 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 27 183))))))))))))))))))))))))))) (allB_succ 26 183 (allA_succ_of_accept 25
  26 183 (accept_3_4 25 26 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 26 183
  (Polychromatic418967fa.accept_7_3_5_1_1_72 24 26 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 26 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 26 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 26 183 (accept_3_4 22 26 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 26 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 26 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 26 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 20
  26 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 26 183 (accept_3_4 19 26
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 26 183
  (Polychromatic418967fa.accept_7_4_5_1_1_418 18 26 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 26 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 26 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 26 183 (accept_3_4 16 26 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 26 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 26 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 26 183 (Polychromatic418967fa.accept_9_5_8_3_1_437 14
  26 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 26 183 (accept_3_4 13 26
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 26 183
  (Polychromatic418967fa.accept_18_12_8_3_1_1627 12 26 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 26 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 26 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 26 183 (accept_3_4 10 26 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 26 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 26 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 26 183 (Polychromatic418967fa.accept_10_8_6_3_1_1394 8
  26 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 26 183 (accept_3_4 7 26 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 26 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 6
  26 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 26 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 5 26 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 26 183 (accept_3_4 4 26 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 26
  183 (Polychromatic418967fa.accept_7_3_5_1_1_72 3 26 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 26 183 (Polychromatic418967fa.accept_9_2_8_3_1_181 2 26 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 26 183 (accept_3_4 1 26 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 26 183)))))))))))))))))))))))))) (allB_succ 25 183 (allA_succ_of_accept 24 25 183
  (Polychromatic418967fa.accept_7_3_4_1_1_71 24 25 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 25 183 (accept_3_5 23 25 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  25 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 25 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 25 183 (Polychromatic418967fa.accept_11_10_3_7_1_2564 21 25 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 25 183 (accept_3_5 20 25 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 25 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 19 25 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 25 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 18 25 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 25 183 (accept_3_5 17 25 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  25 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 25 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 25 183 (Polychromatic418967fa.accept_9_6_7_3_1_436 15 25 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 25 183 (accept_3_5 14 25 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 25 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 13 25 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 25 183
  (Polychromatic418967fa.accept_7_5_4_1_1_412 12 25 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 25 183 (accept_3_5 11 25 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  25 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 25 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 25 183 (Polychromatic418967fa.accept_12_9_1_3_1_350 9 25 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 25 183 (accept_3_5 8 25 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 25 183 (Polychromatic418967fa.accept_10_7_5_3_1_542 7 25 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 25 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 25 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 25 183 (accept_3_5 5 25 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 25
  183 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 25 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 25 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 3 25 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 25 183 (accept_3_5 2 25 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 25 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 1 25 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 25 183))))))))))))))))))))))))) (allB_succ 24 183
  (allA_succ_of_accept 23 24 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 23 24 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 24 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 22 24 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 24 183 3 7 8 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 24 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 20 24 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 24 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 19 24 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 24 183 3 6 8 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 24 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 17 24 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 24 183
  (Polychromatic418967fa.accept_7_2_3_1_1_10 16 24 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 24 183 3 5 8 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 24 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 14 24 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 24 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 13 24 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 24 183 3 4 8 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 24 183
  (Polychromatic418967fa.accept_7_4_3_1_1_87 11 24 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 24 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 10 24 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 24 183 3 3 8 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 24 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 8 24 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 24 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 7 24 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 24 183 3 2 8 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 24 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 5 24 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 24 183 (Polychromatic418967fa.accept_7_4_3_1_1_87 4 24 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 24 183 3 1 8 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 24 183
  (Polychromatic418967fa.accept_7_2_3_1_1_10 2 24 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 24 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 1 24 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 24 183)))))))))))))))))))))))) (allB_succ 23 183 (allA_succ_of_accept 22 23
  183 (accept_3_4 22 23 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 23 183
  (Polychromatic418967fa.accept_12_9_11_3_1_772 21 23 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 23 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 23 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 23 183 (accept_3_4 19 23 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 23 183 (Polychromatic418967fa.accept_21_18_2_15_1_5737 18 23 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 23 183
  (Polychromatic418967fa.accept_7_3_2_1_1_225 17 23 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 23 183 (accept_3_4 16 23 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  23 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 15 23 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 23 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 23 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 23 183 (accept_3_4 13 23 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 23 183 (Polychromatic418967fa.accept_15_12_8_3_1_1995 12 23 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 23 183
  (Polychromatic418967fa.accept_9_2_5_3_1_37 11 23 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 23 183 (accept_3_4 10 23 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  23 183 (Polychromatic418967fa.accept_12_9_11_3_1_772 9 23 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 23 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 23 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 23 183 (accept_3_4 7 23 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 23 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 6 23 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 23 183
  (Polychromatic418967fa.accept_15_5_8_3_1_556 5 23 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 23 183 (accept_3_4 4 23 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 23
  183 (Polychromatic418967fa.accept_7_3_2_1_1_225 3 23 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 23 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 23 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 23 183 (accept_3_4 1 23 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 23 183))))))))))))))))))))))) (allB_succ 22 183 (allA_succ_of_accept 21 22 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 22 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 22 183 (accept_3_5 20 22 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  22 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 22 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 22 183 (Polychromatic418967fa.accept_12_6_10_3_1_1313 18 22 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 22 183 (accept_3_5 17 22 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 22 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 16 22 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 22 183
  (Polychromatic418967fa.accept_9_6_4_3_1_203 15 22 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 22 183 (accept_3_5 14 22 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  22 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 22 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 22 183 (Polychromatic418967fa.accept_15_12_7_3_1_1940 12 22 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 22 183 (accept_3_5 11 22 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 22 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 10 22 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 22 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 22 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 22 183 (accept_3_5 8 22 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 22
  183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 22 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 22 183 (Polychromatic418967fa.accept_9_6_4_3_1_203 6 22 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 22 183 (accept_3_5 5 22 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 22 183 (Polychromatic418967fa.accept_15_4_7_3_1_119 4 22 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 22 183 (Polychromatic418967fa.accept_21_3_1_15_1_4287
  3 22 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 22 183 (accept_3_5 2 22
  183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 22 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 1
  22 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 22 183)))))))))))))))))))))) (allB_succ
  21 183 (allA_succ_of_accept 20 21 183 (Polychromatic418967fa.accept_13_7_8_1_1_2145 20 21 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 21 183 (Polychromatic418967fa.accept_12_7_9_3_1_767
  19 21 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 21 183 3 6 7 61 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 21 183
  (Polychromatic418967fa.accept_12_5_9_3_1_85 17 21 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 21 183 (Polychromatic418967fa.accept_15_1_6_3_1_2827 16 21 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 21 183 3 5 7 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 21 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 21 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 21 183
  (Polychromatic418967fa.accept_12_1_9_3_1_370 13 21 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 21 183 3 4 7 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 21 183 (Polychromatic418967fa.accept_12_11_9_3_1_792 11 21 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 21 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 21 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 21 183 3 3 7 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 21 183
  (Polychromatic418967fa.accept_10_8_1_3_1_1374 8 21 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 21 183 (Polychromatic418967fa.accept_12_7_9_3_1_767 7 21 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 21 183 3 2 7 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 21 183 (Polychromatic418967fa.accept_12_5_9_3_1_85 5 21 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 21 183
  (Polychromatic418967fa.accept_19_4_2_12_1_10527 4 21 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 21 183 3 1 7 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 21 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 21 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 21 183 (Polychromatic418967fa.accept_12_1_9_3_1_370 1 21 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 21 183))))))))))))))))))))) (allB_succ 20 183
  (allA_succ_of_accept 19 20 183 (accept_3_4 19 20 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18
  20 183 (Polychromatic418967fa.accept_12_6_8_3_1_82 18 20 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 20 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 20 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 20 183 (accept_3_4 16 20 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 20 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 20 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 20 183
  (Polychromatic418967fa.accept_9_5_2_3_1_194 14 20 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 20 183 (accept_3_4 13 20 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12
  20 183 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 20 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 20 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 20 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 20 183 (accept_3_4 10 20 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 20 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 9 20 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 20 183
  (Polychromatic418967fa.accept_9_8_2_3_1_447 8 20 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 20 183 (accept_3_4 7 20 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 20
  183 (Polychromatic418967fa.accept_9_6_2_3_1_771 6 20 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 20 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 20 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 20 183 (accept_3_4 4 20 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 20 183 (Polychromatic418967fa.accept_8_3_4_7_1_475 3 20 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 20 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 2 20
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 20 183 (accept_3_4 1 20 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 20 183)))))))))))))))))))) (allB_succ 19 183 (allA_succ_of_accept
  18 19 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 18 19 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 19 183 (accept_3_5 17 19 183 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 19 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 19 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 19 183 (Polychromatic418967fa.accept_9_6_1_3_1_191 15 19 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 19 183 (accept_3_5 14 19 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 19 183 (Polychromatic418967fa.accept_7_6_5_1_1_416 13
  19 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 19 183
  (Polychromatic418967fa.accept_8_4_3_7_1_491 12 19 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 19 183 (accept_3_5 11 19 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  19 183 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 19 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 19 183 (Polychromatic418967fa.accept_12_9_7_3_1_1309 9 19 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 19 183 (accept_3_5 8 19 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 19 183 (Polychromatic418967fa.accept_9_7_1_3_1_443 7 19 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 19 183
  (Polychromatic418967fa.accept_7_6_5_1_1_416 6 19 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 19 183 (accept_3_5 5 19 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 19
  183 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 19 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 19 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 3 19 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 19 183 (accept_3_5 2 19 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 19 183 (Polychromatic418967fa.accept_15_1_4_3_1_1928 1 19 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 19 183))))))))))))))))))) (allB_succ 18 183 (allA_succ_of_accept 17
  18 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 17 18 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 18 183 (Polychromatic418967fa.accept_10_6_8_3_1_930 16 18 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 18 183 3 5 6 61 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 18 183 (Polychromatic418967fa.accept_12_2_6_3_1_331 14
  18 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 18 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 13 18 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 18 183 3 4 6 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 18 183 (Polychromatic418967fa.accept_10_1_8_3_1_947 11 18 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 18 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 10 18 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 18 183 3 3 6 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 18 183
  (Polychromatic418967fa.accept_12_8_6_3_1_366 8 18 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 18 183 (Polychromatic418967fa.accept_19_7_18_12_1_3427 7 18 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 18 183 3 2 6 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 18 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 5 18 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 18 183
  (Polychromatic418967fa.accept_12_4_6_3_1_332 4 18 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 18 183 3 1 6 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 18 183 (Polychromatic418967fa.accept_12_2_6_3_1_331 2 18 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 18 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 18 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 18 183)))))))))))))))))) (allB_succ 17 183
  (allA_succ_of_accept 16 17 183 (accept_3_4 16 17 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15
  17 183 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 17 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 17 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 14 17 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 17 183 (accept_3_4 13 17 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 17 183 (Polychromatic418967fa.accept_7_5_3_1_1_424 12 17 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 17 183
  (Polychromatic418967fa.accept_7_4_3_1_1_87 11 17 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 17 183 (accept_3_4 10 17 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  17 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 9 17 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 17 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 17 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 17 183 (accept_3_4 7 17 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 17 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 17 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 17 183
  (Polychromatic418967fa.accept_7_5_3_1_1_424 5 17 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 17 183 (accept_3_4 4 17 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 17
  183 (Polychromatic418967fa.accept_13_3_4_1_1_363 3 17 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 17 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 17 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 17 183 (accept_3_4 1 17 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 17 183))))))))))))))))) (allB_succ 16 183 (allA_succ_of_accept 15 16 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 15 16 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 16 183 (accept_3_5 14 16 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  16 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 16 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 16 183 (Polychromatic418967fa.accept_17_12_16_13_1_7951 12 16 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 16 183 (accept_3_5 11 16 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 16 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 10 16 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 16 183
  (Polychromatic418967fa.accept_10_9_6_3_1_545 9 16 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 16 183 (accept_3_5 8 16 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 16
  183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 16 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 16 183 (Polychromatic418967fa.accept_7_6_2_1_1_214 6 16 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 16 183 (accept_3_5 5 16 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 16 183 (Polychromatic418967fa.accept_9_4_7_3_1_43 4 16 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 16 183 (Polychromatic418967fa.accept_7_3_2_1_1_225 3
  16 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 16 183 (accept_3_5 2 16 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 16 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 16
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 16 183)))))))))))))))) (allB_succ 15 183
  (allA_succ_of_accept 14 15 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 14 15 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 15 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 13 15 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 15 183 3 4 5 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 15 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 11 15 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 15 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 10 15 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 15 183 3 3 5 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 15 183 (Polychromatic418967fa.accept_9_8_6_3_1_457 8 15 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 15 183
  (Polychromatic418967fa.accept_9_7_6_3_1_456 7 15 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 15 183 3 2 5 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 15 183 (Polychromatic418967fa.accept_9_5_6_3_1_40 5 15 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 15 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 4 15 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 15 183 3 1 5 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 15 183
  (Polychromatic418967fa.accept_9_2_6_3_1_178 2 15 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 15 183 (Polychromatic418967fa.accept_9_1_6_3_1_177 1 15 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 15 183))))))))))))))) (allB_succ 14 183 (allA_succ_of_accept 13 14 183
  (accept_3_4 13 14 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 14 183
  (Polychromatic418967fa.accept_18_12_14_3_1_2655 12 14 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 14 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 14 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 14 183 (accept_3_4 10 14 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 14 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 14 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 14 183 (Polychromatic418967fa.accept_9_8_5_3_1_777 8
  14 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 14 183 (accept_3_4 7 14 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 14 183 (Polychromatic418967fa.accept_9_6_5_3_1_205 6
  14 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 14 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 5 14 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 14 183 (accept_3_4 4 14 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 14
  183 (Polychromatic418967fa.accept_21_3_14_15_1_10526 3 14 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 14 183 (Polychromatic418967fa.accept_9_2_5_3_1_37 2 14 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 14 183 (accept_3_4 1 14 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 14 183)))))))))))))) (allB_succ 13 183 (allA_succ_of_accept 12 13 183
  (Polychromatic418967fa.accept_7_5_6_1_1_407 12 13 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 13 183 (accept_3_5 11 13 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  13 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 13 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 13 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 9 13 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 13 183 (accept_3_5 8 13 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 13 183 (Polychromatic418967fa.accept_9_7_4_3_1_204 7 13 183 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 13 183
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 13 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 13 183 (accept_3_5 5 13 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 13
  183 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 13 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 13 183 (Polychromatic418967fa.accept_19_3_13_12_1_10525 3 13 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 13 183 (accept_3_5 2 13 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 13 183 (Polychromatic418967fa.accept_9_1_4_3_1_201 1 13 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 13 183))))))))))))) (allB_succ 12 183 (allA_succ_of_accept 11 12
  183 (Polychromatic418967fa.accept_7_4_5_1_1_418 11 12 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 12 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 10 12 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 12 183 3 3 4 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 12 183 (Polychromatic418967fa.accept_13_8_12_1_1_4662 8 12 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 12 183
  (Polychromatic418967fa.accept_15_7_12_3_1_1137 7 12 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 12 183 3 2 4 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 12 183 (Polychromatic418967fa.accept_10_5_2_3_1_239 5 12 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 12 183 (Polychromatic418967fa.accept_7_4_5_1_1_418 4 12 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 12 183 3 1 4 61 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 12 183
  (Polychromatic418967fa.accept_13_2_12_1_1_343 2 12 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 12 183 (Polychromatic418967fa.accept_10_1_2_3_1_1910 1 12 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 12 183)))))))))))) (allB_succ 11 183 (allA_succ_of_accept 10 11 183
  (accept_3_4 10 11 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 11 183
  (Polychromatic418967fa.accept_12_9_11_3_1_772 9 11 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 11 183 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 11 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 11 183 (accept_3_4 7 11 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 11 183 (Polychromatic418967fa.accept_9_6_2_3_1_771 6 11 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 11 183 (Polychromatic418967fa.accept_7_5_4_1_1_412 5
  11 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 11 183 (accept_3_4 4 11 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 11 183 (Polychromatic418967fa.accept_7_3_4_1_1_71 3 11
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 11 183
  (Polychromatic418967fa.accept_6_2_5_3_1_16 2 11 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 11 183 (accept_3_4 1 11 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 11
  183))))))))))) (allB_succ 10 183 (allA_succ_of_accept 9 10 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 10 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 10 183 (accept_3_5 8 10 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 10 183 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 10
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 10 183
  (Polychromatic418967fa.accept_9_6_1_3_1_191 6 10 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 10 183 (accept_3_5 5 10 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 10
  183 (Polychromatic418967fa.accept_7_4_3_1_1_87 4 10 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 10 183 (Polychromatic418967fa.accept_11_3_10_7_1_129 3 10 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 10 183 (accept_3_5 2 10 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 10 183 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 10 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 10 183)))))))))) (allB_succ 9 183 (allA_succ_of_accept 8 9 183
  (Polychromatic418967fa.accept_13_8_9_1_1_2147 8 9 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 9 183 (Polychromatic418967fa.accept_12_7_9_3_1_767 7 9 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 9 183 3 2 3 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 9 183 (Polychromatic418967fa.accept_11_5_9_7_1_411 5 9 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 9 183
  (Polychromatic418967fa.accept_10_4_9_3_1_1907 4 9 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 9 183 3 1 3 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 9 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 9 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 9 183 (Polychromatic418967fa.accept_12_1_9_3_1_370 1 9 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 9 183))))))))) (allB_succ 8 183
  (allA_succ_of_accept 7 8 183 (accept_3_4 7 8 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 8 183
  (Polychromatic418967fa.accept_9_6_8_3_1_183 6 8 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 8 183 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 8 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 8 183 (accept_3_4 4 8 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 8 183 (Polychromatic418967fa.accept_17_3_8_13_1_5361 3 8 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 8 183 (Polychromatic418967fa.accept_9_2_8_3_1_181 2 8
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 8 183 (accept_3_4 1 8 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 8 183)))))))) (allB_succ 7 183 (allA_succ_of_accept 6 7 183
  (Polychromatic418967fa.accept_9_6_7_3_1_436 6 7 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 7 183 (accept_3_5 5 7 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 7 183
  (Polychromatic418967fa.accept_6_4_1_3_1_77 4 7 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 7 183 (Polychromatic418967fa.accept_13_3_7_1_1_334 3 7 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 7 183 (accept_3_5 2 7 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 7 183 (Polychromatic418967fa.accept_9_1_7_3_1_41 1 7 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 7 183))))))) (allB_succ 6 183 (allA_succ_of_accept 5 6 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 5 6 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 6 183 (Polychromatic418967fa.accept_9_4_6_3_1_179 4 6 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 6 183 3 1 2 61 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 6 183 (Polychromatic418967fa.accept_7_2_6_1_1_73 2 6 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 6 183
  (Polychromatic418967fa.accept_4_1_2_3_1_9 1 6 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 6 183)))))) (allB_succ 5 183 (allA_succ_of_accept 4 5 183 (accept_3_4 4 5 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 5 183 (Polychromatic418967fa.accept_7_3_5_1_1_72 3 5 183 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 5 183 (Polychromatic418967fa.accept_4_2_1_3_1_27 2 5
  183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 5 183 (accept_3_4 1 5 183
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 5 183))))) (allB_succ 4 183 (allA_succ_of_accept 3 4 183
  (Polychromatic418967fa.accept_7_3_4_1_1_71 3 4 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 4 183 (accept_3_5 2 4 183 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 4 183
  (Polychromatic418967fa.accept_6_1_4_3_1_14 1 4 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 4 183)))) (allB_succ 3 183 (allA_succ_of_accept 2 3 183 (Polychromatic418967fa.accept_7_2_3_1_1_10 2 3 183
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 3 183
  (Polychromatic418967fa.accept_21_1_3_15_1_5797 1 3 183 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 3 183))) (allB_succ 2 183 (allA_succ_of_accept 1 2 183 (accept_3_4 1 2 183 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 2 183)) (allB_two
  183)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


