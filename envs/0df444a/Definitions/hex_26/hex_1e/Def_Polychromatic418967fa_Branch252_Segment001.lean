-- Prove2me | Definitions.hex_26.hex_1e.Def_Polychromatic418967fa_Branch252_Segment001
-- name    : Polychromatic418967fa_Branch252_Segment001
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:43:29.096453+00:00
-- url     : https://prove2.me/theorems/261e65c6-9ac2-4782-996a-b1e9c5a29593
-- title:
--   Polychromatic branch proof segment
-- statement:
--   Checked segment of the pinned Polychromatic branch proof. Kernel types, definition values and allowed axioms match the original proof.
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/FourThree/Compute.lean

import Definitions.hex_c1.hex_a3.Def_Polychromatic418967fa_Helpers016
import Definitions.hex_fd.hex_88.Def_Polychromatic418967fa_Branch252_Segment000
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.defProp false

def Polychromatic418967fa.branch_252_segment_001 : allB 143 252 :=
  allB_succ' 111 142 252 (Eq.refl Bool.true) (allA_succ_of_gcd 110 142 252 2 55 71 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 142 252
  (Polychromatic418967fa.accept_15_4_7_12_1_5538 109 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 108 142 252 2 54 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 107 142 252 (accept_3_5 107 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 142 252 2 53 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 105 142 252 (Polychromatic418967fa.accept_13_1_12_5_1_1601 105 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 142 252 2 52 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 142 252
  (Polychromatic418967fa.accept_25_3_17_2_1_15303 103 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 142 252 2 51 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 142 252 (accept_3_5 101 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 142 252 2 50 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 142 252 (Polychromatic418967fa.accept_13_8_12_5_1_1604 99 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 142 252 2 49 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 142 252
  (Polychromatic418967fa.accept_13_6_12_5_1_2304 97 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 142 252 2 48 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 142 252 (accept_3_5 95 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 142 252 2 47 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 142 252 (Polychromatic418967fa.accept_13_2_12_5_1_1602 93 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 142 252 2 46 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 142 252
  (Polychromatic418967fa.accept_19_15_9_5_1_5656 91 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 142 252 2 45 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 142 252 (accept_3_5 89 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 142 252 2 44 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 142 252 (Polychromatic418967fa.accept_20_7_2_12_1_6642 87 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 142 252 2 43 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 142 252
  (Polychromatic418967fa.accept_13_7_12_5_1_1603 85 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 142 252 2 42 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 142 252 (accept_3_5 83 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 142 252 2 41 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 142 252 (Polychromatic418967fa.accept_15_6_7_12_1_869 81 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 142 252 2 40 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 142 252
  (Polychromatic418967fa.accept_13_1_12_5_1_1601 79 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 142 252 2 39 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 142 252 (accept_3_5 77 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 142 252 2 38 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 142 252 (Polychromatic418967fa.accept_17_7_6_14_1_6737 75 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 142 252 2 37 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 142 252
  (Polychromatic418967fa.accept_13_8_12_5_1_1604 73 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 142 252 2 36 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 142 252 (accept_3_5 71 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 142 252 2 35 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 142 252 (Polychromatic418967fa.accept_13_4_12_5_1_476 69 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 142 252 2 34 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 142 252
  (Polychromatic418967fa.accept_13_2_12_5_1_1602 67 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 142 252 2 33 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 142 252 (accept_3_5 65 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 142 252 2 32 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 142 252 (Polychromatic418967fa.accept_15_3_7_12_1_372 63 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 142 252 2 31 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 142 252
  (Polychromatic418967fa.accept_19_4_9_5_1_8572 61 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 142 252 2 30 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 142 252 (accept_3_5 59 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 142 252 2 29 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 142 252 (Polychromatic418967fa.accept_20_17_2_12_1_8168 57 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 142 252 2 28 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 142 252
  (Polychromatic418967fa.accept_15_10_7_12_1_2490 55 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 54 142 252 2 27 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 53 142 252 (accept_3_5 53 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 142 252 2 26 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 142 252 (Polychromatic418967fa.accept_15_6_7_12_1_869 51 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 142 252 2 25 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 142 252
  (Polychromatic418967fa.accept_15_4_7_12_1_5538 49 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 142 252 2 24 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 142 252 (accept_3_5 47 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 142 252 2 23 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 142 252 (Polychromatic418967fa.accept_13_6_12_5_1_2304 45 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 142 252 2 22 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 142 252
  (Polychromatic418967fa.accept_13_4_12_5_1_476 43 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 142 252 2 21 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 142 252 (accept_3_5 41 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 142 252 2 20 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 142 252 (Polychromatic418967fa.accept_19_1_9_5_1_9939 39 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 142 252 2 19 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 142 252
  (Polychromatic418967fa.accept_17_3_6_14_1_4312 37 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 142 252 2 18 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 142 252 (accept_3_5 35 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 142 252 2 17 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 142 252 (Polychromatic418967fa.accept_13_7_12_5_1_1603 33 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 142 252 2 16 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 142 252
  (Polychromatic418967fa.accept_19_12_9_5_1_8593 31 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 142 252 2 15 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 142 252 (accept_3_5 29 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 142 252 2 14 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 27 142 252 (Polychromatic418967fa.accept_13_1_12_5_1_1601 27 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 142 252 2 13 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 142 252
  (Polychromatic418967fa.accept_15_10_7_12_1_2490 25 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 24 142 252 2 12 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 23 142 252 (accept_3_5 23 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 142 252 2 11 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 142 252 (Polychromatic418967fa.accept_13_8_12_5_1_1604 21 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 142 252 2 10 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 142 252
  (Polychromatic418967fa.accept_13_6_12_5_1_2304 19 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 142 252 2 9 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 142 252 (accept_3_5 17 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 142 252 2 8 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 15 142 252 (Polychromatic418967fa.accept_13_2_12_5_1_1602 15 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 142 252 2 7 71 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 142 252
  (Polychromatic418967fa.accept_19_13_9_5_1_8541 13 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 142 252 2 6 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 142 252 (accept_3_5 11 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 142 252 2 5 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 142 252 (Polychromatic418967fa.accept_20_9_2_12_1_5144 9 142 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 142 252 2 4 71 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 142 252
  (Polychromatic418967fa.accept_13_7_12_5_1_1603 7 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 142 252 2 3 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 142 252 (accept_3_5 5 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 142
  252 2 2 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3
  142 252 (Polychromatic418967fa.accept_15_3_7_12_1_372 3 142 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 2 142 252 2 1 71 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 1 142 252 (Polychromatic418967fa.accept_13_1_12_5_1_1601 1 142 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 142
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 112 141 252 (Eq.refl Bool.true) (allA_succ_of_gcd 111 141 252 3 37 47 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 110 141 252
  (Polychromatic418967fa.accept_13_6_11_5_1_133 110 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 141 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 109 141 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 141 252 3 36 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 141 252 (Polychromatic418967fa.accept_11_8_9_10_1_503
  107 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 141 252
  (Polychromatic418967fa.accept_10_6_1_2_1_874 106 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 105 141 252 3 35 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 104 141 252 (Polychromatic418967fa.accept_16_8_13_12_1_3809 104 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 141 252
  (Polychromatic418967fa.accept_10_3_1_2_1_521 103 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 141 252 3 34 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 141 252 (Polychromatic418967fa.accept_22_13_9_10_1_15235 101 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 141 252
  (Polychromatic418967fa.accept_11_1_9_10_1_184 100 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 99 141 252 3 33 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 98 141 252 (Polychromatic418967fa.accept_13_7_11_5_1_2302 98 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 141 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 97 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 141 252 3 32 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 141 252 (Polychromatic418967fa.accept_15_5_6_12_1_916 95 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 141 252
  (Polychromatic418967fa.accept_13_3_11_5_1_2348 94 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 93 141 252 3 31 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 92 141 252 (Polychromatic418967fa.accept_15_2_6_12_1_1613 92 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 141 252
  (Polychromatic418967fa.accept_20_11_1_12_1_3803 91 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 90 141 252 3 30 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 89 141 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 89 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 141 252
  (Polychromatic418967fa.accept_16_8_13_12_1_3809 88 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 87 141 252 3 29 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 86 141 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 86 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 141 252
  (Polychromatic418967fa.accept_11_8_9_10_1_503 85 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 141 252 3 28 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 141 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 83 141 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 141 252
  (Polychromatic418967fa.accept_15_7_6_12_1_1614 82 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 141 252 3 27 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 141 252 (Polychromatic418967fa.accept_15_5_6_12_1_916 80 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 141 252
  (Polychromatic418967fa.accept_10_9_1_2_1_522 79 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 141 252 3 26 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 141 252 (Polychromatic418967fa.accept_15_2_6_12_1_1613 77 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 141 252
  (Polychromatic418967fa.accept_10_6_1_2_1_874 76 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 141 252 3 25 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 141 252 (Polychromatic418967fa.accept_11_8_9_10_1_503 74 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 141 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 73 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 141 252 3 24 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 141 252 (Polychromatic418967fa.accept_13_6_11_5_1_133 71 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 141 252
  (Polychromatic418967fa.accept_15_10_6_12_1_1645 70 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 69 141 252 3 23 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 68 141 252 (Polychromatic418967fa.accept_13_3_11_5_1_2348 68 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 141 252
  (Polychromatic418967fa.accept_11_1_9_10_1_184 67 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 141 252 3 22 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 141 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 65 141 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 141 252
  (Polychromatic418967fa.accept_23_18_3_22_1_10551 64 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 63 141 252 3 21 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 62 141 252 (Polychromatic418967fa.accept_15_2_6_12_1_1613 62 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 141 252
  (Polychromatic418967fa.accept_17_10_5_14_1_4203 61 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 60 141 252 3 20 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 59 141 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 59 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 141 252
  (Polychromatic418967fa.accept_13_6_11_5_1_133 58 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 141 252 3 19 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 141 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 56 141 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 141 252
  (Polychromatic418967fa.accept_13_3_11_5_1_2348 55 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 141 252 3 18 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 141 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 53 141 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 141 252 (Polychromatic418967fa.accept_11_8_9_10_1_503
  52 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 141 252 3 17 47 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 141 252
  (Polychromatic418967fa.accept_15_5_6_12_1_916 50 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 141 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 49 141 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 141 252 3 16 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 141 252 (Polychromatic418967fa.accept_15_2_6_12_1_1613
  47 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 141 252
  (Polychromatic418967fa.accept_10_6_1_2_1_874 46 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 141 252 3 15 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 141 252 (Polychromatic418967fa.accept_17_10_5_14_1_4203 44 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 141 252
  (Polychromatic418967fa.accept_10_3_1_2_1_521 43 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 141 252 3 14 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 141 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 41 141 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 141 252
  (Polychromatic418967fa.accept_15_10_6_12_1_1645 40 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 39 141 252 3 13 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 38 141 252 (Polychromatic418967fa.accept_27_11_6_9_1_15341 38 141 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 141 252
  (Polychromatic418967fa.accept_15_7_6_12_1_1614 37 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 141 252 3 12 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 141 252 (Polychromatic418967fa.accept_15_5_6_12_1_916 35 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 141 252
  (Polychromatic418967fa.accept_11_1_9_10_1_184 34 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 141 252 3 11 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 141 252 (Polychromatic418967fa.accept_13_6_11_5_1_133 32 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 141 252
  (Polychromatic418967fa.accept_16_15_13_12_1_1787 31 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 30 141 252 3 10 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 141 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 29 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 141 252
  (Polychromatic418967fa.accept_27_1_6_9_1_15340 28 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 141 252 3 9 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 141 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 26 141 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 141 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 25 141 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 141 252 3 8 47 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 141 252
  (Polychromatic418967fa.accept_10_3_1_2_1_521 23 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 141 252 (Polychromatic418967fa.accept_15_7_6_12_1_1614 22 141 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 141 252 3 7 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 141 252 (Polychromatic418967fa.accept_13_7_11_5_1_2302
  20 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 141 252
  (Polychromatic418967fa.accept_10_9_1_2_1_522 19 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 141 252 3 6 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 141 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 17 141 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 141 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 16 141
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 141 252 3 5 47 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 141 252
  (Polychromatic418967fa.accept_19_14_8_5_1_8606 14 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 141 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 13 141 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 141 252 3 4 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 141 252
  (Polychromatic418967fa.accept_20_11_1_12_1_3803 11 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 141 252 (Polychromatic418967fa.accept_15_10_6_12_1_1645 10 141 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 141 252 3 3 47 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 141 252
  (Polychromatic418967fa.accept_11_8_9_10_1_503 8 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 141 252 (Polychromatic418967fa.accept_13_7_11_5_1_2302 7 141 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 141 252 3 2 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 141 252 (Polychromatic418967fa.accept_15_5_6_12_1_916 5 141 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 141 252
  (Polychromatic418967fa.accept_16_4_13_12_1_1740 4 141 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 141 252 3 1 47 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 141 252 (Polychromatic418967fa.accept_15_2_6_12_1_1613 2 141 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 141 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 1 141 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 141
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 113 140 252 (Eq.refl Bool.true) (allA_succ_of_gcd 112 140 252 28 4 5 9 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 111 140 252
  (Polychromatic418967fa.accept_15_6_5_12_1_1642 111 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 110 140 252 2 55 70 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 109 140 252 (accept_3_4 109 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 140 252 4 27 35 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 140 252 (Polychromatic418967fa.accept_15_2_5_12_1_369 107 140 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 140 252 2 53 70 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 105 140 252 7 15 20 36 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 104 140 252 4 26 35 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 140 252
  (accept_3_4 103 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 140 252 2 51 70 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 140 252
  (Polychromatic418967fa.accept_19_6_7_5_1_256 101 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 140 252 4 25 35 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 140 252 (Polychromatic418967fa.accept_13_8_10_5_1_977 99 140 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 140 252 14 7 10 18 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 140 252 (accept_3_4 97 140 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 140 252 4 24 35 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 140 252
  (Polychromatic418967fa.accept_13_4_10_5_1_1644 95 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 140 252 2 47 70 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 140 252 (Polychromatic418967fa.accept_13_2_10_5_1_1643 93 140 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 140 252 4 23 35 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 91 140 252 7 13 20 36 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 90 140 252 2 45 70 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 140 252
  (Polychromatic418967fa.accept_19_13_7_5_1_5712 89 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 140 252 4 22 35 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 140 252 (Polychromatic418967fa.accept_25_12_15_2_1_15339 87 140 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 140 252 2 43 70 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 140 252 (accept_3_4 85 140 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 140 252 28 3 5 9 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 140 252 (Polychromatic418967fa.accept_15_8_5_12_1_4453
  83 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 140 252 2 41 70 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 140 252
  (Polychromatic418967fa.accept_15_6_5_12_1_1642 81 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 140 252 4 20 35 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 140 252 (accept_3_4 79 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 140 252 2 39 70 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 77 140 252 7 11 20 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 76 140 252 4 19 35 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 140 252 (Polychromatic418967fa.accept_11_9_8_10_1_934 75 140
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 140 252 2 37 70 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 140 252 (accept_3_4 73
  140 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 140 252 4 18 35 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 140 252
  (Polychromatic418967fa.accept_13_6_10_5_1_1648 71 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 140 252 14 5 10 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 140 252 (Polychromatic418967fa.accept_13_4_10_5_1_1644 69 140 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 140 252 4 17 35 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 140 252 (accept_3_4 67 140 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 140 252 2 33 70 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 140 252
  (Polychromatic418967fa.accept_23_19_2_22_1_13695 65 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 64 140 252 4 16 35 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 63 140 252 7 9 20 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 62 140 252 2 31 70 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 140 252 (accept_3_4 61 140 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 60 140 252 4 15 35 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 59 140 252 (Polychromatic418967fa.accept_19_2_7_5_1_3067 59 140 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 140 252 2 29 70 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 140 252
  (Polychromatic418967fa.accept_23_11_2_22_1_7053 57 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 56 140 252 28 2 5 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 140 252 (accept_3_4 55 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 140 252 2 27 70 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 140 252 (Polychromatic418967fa.accept_11_9_8_10_1_934 53 140 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 140 252 4 13 35 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 140 252
  (Polychromatic418967fa.accept_15_6_5_12_1_1642 51 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 140 252 2 25 70 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 49 140 252 7 7 20 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 48 140 252 4 12 35 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 47 140 252 (Polychromatic418967fa.accept_13_8_10_5_1_977 47 140 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 140 252 2 23 70 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 140 252
  (Polychromatic418967fa.accept_13_6_10_5_1_1648 45 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 140 252 4 11 35 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 140 252 (accept_3_4 43 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 140 252 14 3 10 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 140 252 (Polychromatic418967fa.accept_13_2_10_5_1_1643 41 140 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 140 252 4 10 35 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 140 252
  (Polychromatic418967fa.accept_15_9_5_12_1_1640 39 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 140 252 2 19 70 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 140 252 (accept_3_4 37 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 140 252 4 9 35 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 35 140 252 7 5 20 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 34 140 252 2 17 70 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 140 252 (Polychromatic418967fa.accept_22_11_8_10_1_13740 33 140 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 140 252 4 8 35 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 140 252 (accept_3_4 31 140 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 140 252 2 15 70 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 140 252
  (Polychromatic418967fa.accept_19_10_7_5_1_5653 29 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 140 252 28 1 5 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 140 252 (Polychromatic418967fa.accept_22_5_8_10_1_12151 27 140 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 140 252 2 13 70 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 140 252 (accept_3_4 25 140 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 140 252 4 6 35 63 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 140 252 (Polychromatic418967fa.accept_15_8_5_12_1_4453
  23 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 140 252 2 11 70 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 140 252 7 3 20 36
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 140 252 4 5 35 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 140 252
  (accept_3_4 19 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 140 252 2 9 70 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 140 252
  (Polychromatic418967fa.accept_13_4_10_5_1_1644 17 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 140 252 4 4 35 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 15 140 252 (Polychromatic418967fa.accept_13_2_10_5_1_1643 15 140 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 140 252 14 1 10 18 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 140 252 (accept_3_4 13 140 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 12 140 252 4 3 35 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 140 252 (Polychromatic418967fa.accept_22_11_8_10_1_13740 11 140
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 140 252 2 5 70 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 140 252
  (Polychromatic418967fa.accept_11_9_8_10_1_934 9 140 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 140 252 4 2 35 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 7 140 252 7 1 20 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 6 140 252 2 3 70 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 140 252 (Polychromatic418967fa.accept_22_5_8_10_1_12151 5 140 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 140 252 4 1 35 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 140 252 (Polychromatic418967fa.accept_19_3_7_5_1_12632 3 140 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 140 252 2 1 70 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 140 252 (accept_3_4 1
  140 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 140
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 114 139 252 (Eq.refl Bool.true) (allA_succ_of_accept 113 139 252 (accept_3_5 113 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 139 252 (Polychromatic418967fa.accept_15_7_4_12_1_2530 112
  139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 139 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 111 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 139 252 (accept_3_5 110 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 139 252 (Polychromatic418967fa.accept_19_14_6_5_1_9917 109 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 108 139 252 (Polychromatic418967fa.accept_13_4_9_5_1_1641 108 139 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 139 252 (accept_3_5 107 139 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 139 252 (Polychromatic418967fa.accept_13_2_9_5_1_959
  106 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 139 252
  (Polychromatic418967fa.accept_13_1_9_5_1_1598 105 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 139 252 (accept_3_5 104 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 139 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 103 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 139 252 (Polychromatic418967fa.accept_11_3_7_10_1_180 102 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 139 252 (accept_3_5 101 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 139 252 (Polychromatic418967fa.accept_16_4_11_12_1_1775 100
  139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 139 252
  (Polychromatic418967fa.accept_15_9_4_12_1_1611 99 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 139 252 (accept_3_5 98 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 139 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887 97 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 139 252 (Polychromatic418967fa.accept_17_11_3_14_1_6736 96 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 139 252 (accept_3_5 95 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 139 252 (Polychromatic418967fa.accept_13_3_9_5_1_2340 94 139
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 139 252
  (Polychromatic418967fa.accept_13_2_9_5_1_959 93 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 139 252 (accept_3_5 92 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 139 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 91 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 139 252 (Polychromatic418967fa.accept_16_10_11_12_1_4835 90 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 139 252 (accept_3_5 89 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 139 252 (Polychromatic418967fa.accept_16_8_11_12_1_962 88 139
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 139 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 87 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 139 252 (accept_3_5 86 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 139 252 (Polychromatic418967fa.accept_22_19_7_10_1_15338 85 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 139 252 (Polychromatic418967fa.accept_15_9_4_12_1_1611 84 139 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 139 252 (accept_3_5 83 139 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 139 252 (Polychromatic418967fa.accept_13_4_9_5_1_1641
  82 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 139 252
  (Polychromatic418967fa.accept_10_1_9_2_1_45 81 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 139 252 (accept_3_5 80 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 139 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 79 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 139 252 (Polychromatic418967fa.accept_22_12_7_10_1_15184 78 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 139 252 (accept_3_5 77 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 139 252 (Polychromatic418967fa.accept_15_1_4_12_1_2401 76 139
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 139 252
  (Polychromatic418967fa.accept_19_18_6_5_1_4321 75 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 139 252 (accept_3_5 74 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 139 252 (Polychromatic418967fa.accept_20_13_19_12_1_5143 73 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 139 252 (Polychromatic418967fa.accept_16_8_11_12_1_962 72 139 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 139 252 (accept_3_5 71 139 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 139 252
  (Polychromatic418967fa.accept_17_2_3_14_1_8043 70 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 69 139 252 (Polychromatic418967fa.accept_11_3_7_10_1_180 69 139 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 139 252 (accept_3_5 68 139 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 139 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887 67 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 139 252
  (Polychromatic418967fa.accept_13_1_9_5_1_1598 66 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 139 252 (accept_3_5 65 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 139 252 (Polychromatic418967fa.accept_19_7_6_5_1_4320 64 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 139 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 63 139 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 139 252 (accept_3_5 62 139 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 139 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 61 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 139 252
  (Polychromatic418967fa.accept_19_3_6_5_1_9947 60 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 139 252 (accept_3_5 59 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 139 252 (Polychromatic418967fa.accept_11_3_7_10_1_180 58 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 139 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887 57 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 139 252 (accept_3_5 56 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 139 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 55 139 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 139 252
  (Polychromatic418967fa.accept_13_2_9_5_1_959 54 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 139 252 (accept_3_5 53 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 139 252 (Polychromatic418967fa.accept_15_7_4_12_1_2530 52 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 139 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 51 139 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 139 252 (accept_3_5 50 139 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 139 252 (Polychromatic418967fa.accept_16_1_11_12_1_1774 49 139 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 139 252
  (Polychromatic418967fa.accept_22_4_7_10_1_12171 48 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 139 252 (accept_3_5 47 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 139 252 (Polychromatic418967fa.accept_15_1_4_12_1_2401 46 139 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 139 252 (Polychromatic418967fa.accept_17_11_3_14_1_6736 45 139
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 139 252 (accept_3_5 44 139
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 139 252
  (Polychromatic418967fa.accept_13_4_9_5_1_1641 43 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 139 252 (Polychromatic418967fa.accept_13_3_9_5_1_2340 42 139 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 139 252 (accept_3_5 41 139 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 139 252 (Polychromatic418967fa.accept_13_1_9_5_1_1598 40 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 139 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 39 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 139 252 (accept_3_5 38 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 139 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887 37 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 139 252 (Polychromatic418967fa.accept_11_3_7_10_1_180 36 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 139 252 (accept_3_5 35 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 139 252 (Polychromatic418967fa.accept_19_15_6_5_1_4356 34 139
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 139 252
  (Polychromatic418967fa.accept_16_1_11_12_1_1774 33 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 139 252 (accept_3_5 32 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 139 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 31 139 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 139 252 (Polychromatic418967fa.accept_13_4_9_5_1_1641 30 139
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 139 252 (accept_3_5 29 139
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 139 252
  (Polychromatic418967fa.accept_13_2_9_5_1_959 28 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 139 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887 27 139 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 139 252 (accept_3_5 26 139 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 139 252 (Polychromatic418967fa.accept_11_3_7_10_1_180 25 139 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 139 252
  (Polychromatic418967fa.accept_15_9_4_12_1_1611 24 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 139 252 (accept_3_5 23 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 139 252 (Polychromatic418967fa.accept_15_7_4_12_1_2530 22 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 139 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 21 139 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 139 252 (accept_3_5 20 139 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 139 252 (Polychromatic418967fa.accept_17_2_3_14_1_8043 19 139 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 139 252
  (Polychromatic418967fa.accept_19_18_6_5_1_4321 18 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 139 252 (accept_3_5 17 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 139 252 (Polychromatic418967fa.accept_13_3_9_5_1_2340 16 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 139 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 15 139 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 139 252 (accept_3_5 14 139 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 139 252 (Polychromatic418967fa.accept_20_13_19_12_1_5143 13 139 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 139 252
  (Polychromatic418967fa.accept_22_12_7_10_1_15184 12 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 139 252 (accept_3_5 11 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 139 252 (Polychromatic418967fa.accept_16_10_11_12_1_4835 10 139 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 139 252 (Polychromatic418967fa.accept_15_9_4_12_1_1611
  9 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 139 252 (accept_3_5 8
  139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 139 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 7 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 139 252 (Polychromatic418967fa.accept_17_6_3_14_1_2078 6 139 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 139 252 (accept_3_5 5 139 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 139 252 (Polychromatic418967fa.accept_13_4_9_5_1_1641 4 139 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 139 252 (Polychromatic418967fa.accept_11_3_7_10_1_180
  3 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 139 252 (accept_3_5 2
  139 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 139 252
  (Polychromatic418967fa.accept_10_1_9_2_1_45 1 139 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 139
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 115 138 252 (Eq.refl Bool.true) (allA_succ_of_gcd 114 138 252 6 19 23 42 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 138 252
  (Polychromatic418967fa.accept_15_8_3_12_1_1657 113 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 112 138 252 2 56 69 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 111 138 252 3 37 46 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 110 138 252 2 55 69 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 138 252
  (Polychromatic418967fa.accept_16_13_10_12_1_1811 109 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 108 138 252 6 18 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 107 138 252 (Polychromatic418967fa.accept_13_3_8_5_1_974 107 138 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 138 252 2 53 69 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 105 138 252 3 35 46 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 104 138 252 2 52 69 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 138 252
  (Polychromatic418967fa.accept_13_12_8_5_1_976 103 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 138 252 6 17 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 138 252 (Polychromatic418967fa.accept_13_10_8_5_1_1616 101 138 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 138 252 2 50 69 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 99 138 252 3 33 46 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 98 138 252 2 49 69 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 138 252
  (Polychromatic418967fa.accept_15_7_3_12_1_365 97 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 138 252 6 16 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 138 252 (Polychromatic418967fa.accept_10_5_8_2_1_517 95 138 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 138 252 2 47 69 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 93 138 252 3 31 46 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 92 138 252 2 46 69 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 138 252
  (Polychromatic418967fa.accept_16_11_10_12_1_4832 91 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 90 138 252 6 15 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 89 138 252 (Polychromatic418967fa.accept_24_17_18_12_1_1812 89 138 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 138 252 2 44 69 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 138 252 3 29 46 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 138 252 2 43 69
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 138 252
  (Polychromatic418967fa.accept_10_5_8_2_1_517 85 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 138 252 6 14 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 138 252 (Polychromatic418967fa.accept_15_8_3_12_1_1657 83 138 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 138 252 2 41 69 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 138 252 3 27 46 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 138 252 2 40 69 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 138 252
  (Polychromatic418967fa.accept_13_1_8_5_1_2315 79 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 138 252 6 13 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 138 252 (Polychromatic418967fa.accept_13_12_8_5_1_976 77 138 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 138 252 2 38 69 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 138 252 3 25 46 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 138 252 2 37 69 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 138 252
  (Polychromatic418967fa.accept_15_13_3_12_1_1609 73 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 72 138 252 6 12 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 71 138 252 (Polychromatic418967fa.accept_11_5_6_10_1_1432 71 138 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 138 252 2 35 69 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 138 252 3 23 46 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 138 252 2 34 69 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 138 252
  (Polychromatic418967fa.accept_15_7_3_12_1_365 67 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 138 252 6 11 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 138 252 (Polychromatic418967fa.accept_10_5_8_2_1_517 65 138 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 138 252 2 32 69 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 138 252 3 21 46 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 138 252 2 31 69 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 138 252
  (Polychromatic418967fa.accept_16_13_10_12_1_1811 61 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 60 138 252 6 10 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 59 138 252 (Polychromatic418967fa.accept_16_11_10_12_1_4832 59 138 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 138 252 2 29 69 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 138 252 3 19 46 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 138 252 2 28 69
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 138 252
  (Polychromatic418967fa.accept_10_5_8_2_1_517 55 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 138 252 6 9 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 138 252 (Polychromatic418967fa.accept_13_1_8_5_1_2315 53 138 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 138 252 2 26 69 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 138 252 3 17 46 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 138 252 2 25 69 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 138 252
  (Polychromatic418967fa.accept_11_5_6_10_1_1432 49 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 138 252 6 8 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 138 252 (Polychromatic418967fa.accept_15_2_3_12_1_891 47 138 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 138 252 2 23 69 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 138 252 3 15 46 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 138 252 2 22 69 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 138 252
  (Polychromatic418967fa.accept_15_13_3_12_1_1609 43 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 42 138 252 6 7 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 41 138 252 (Polychromatic418967fa.accept_24_17_18_12_1_1812 41 138 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 138 252 2 20 69 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 138 252 3 13 46 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 138 252 2 19 69
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 138 252
  (Polychromatic418967fa.accept_15_7_3_12_1_365 37 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 138 252 6 6 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 138 252 (Polychromatic418967fa.accept_10_5_8_2_1_517 35 138 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 138 252 2 17 69 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 138 252 3 11 46 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 138 252 2 16 69 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 138 252
  (Polychromatic418967fa.accept_24_7_18_12_1_15258 31 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 30 138 252 6 5 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 138 252 (Polychromatic418967fa.accept_13_3_8_5_1_974 29 138 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 138 252 2 14 69 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 138 252 3 9 46 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 138 252 2 13 69 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 138 252
  (Polychromatic418967fa.accept_10_5_8_2_1_517 25 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 138 252 6 4 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 138 252 (Polychromatic418967fa.accept_13_10_8_5_1_1616 23 138 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 138 252 2 11 69 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 138 252 3 7 46 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 138 252 2 10 69 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 138 252
  (Polychromatic418967fa.accept_16_3_10_12_1_4814 19 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 18 138 252 6 3 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 17 138 252 (Polychromatic418967fa.accept_15_2_3_12_1_891 17 138 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 138 252 2 8 69 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 138 252 3 5 46 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 138 252 2 7 69 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 138 252
  (Polychromatic418967fa.accept_15_13_3_12_1_1609 13 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 138 252 6 2 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 138 252 (Polychromatic418967fa.accept_16_11_10_12_1_4832 11 138 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 138 252 2 5 69 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 138 252 3 3 46 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 138 252 2 4 69 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 138 252
  (Polychromatic418967fa.accept_15_7_3_12_1_365 7 138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 138 252 6 1 23 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 138 252 (Polychromatic418967fa.accept_10_5_8_2_1_517 5 138 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 138 252 2 2 69 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 138 252 3 1 46 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 138 252 2 1 69 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 138 252 (Polychromatic418967fa.accept_13_1_8_5_1_2315 1
  138 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 138
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 116 137 252 (Eq.refl Bool.true) (allA_succ_of_accept 115 137 252 (accept_3_4 115 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 137 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 114 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 137 252
  (Polychromatic418967fa.accept_19_18_4_5_1_5723 113 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 112 137 252 (accept_3_4 112 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 111 137 252 (Polychromatic418967fa.accept_15_6_2_12_1_885 111 137 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 137 252
  (Polychromatic418967fa.accept_15_5_2_12_1_2543 110 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 137 252 (accept_3_4 109 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 108 137 252 (Polychromatic418967fa.accept_15_3_2_12_1_2469 108 137 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 137 252
  (Polychromatic418967fa.accept_19_12_4_5_1_9936 107 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 106 137 252 (accept_3_4 106 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 105 137 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 105 137 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 137 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 104 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 137 252 (accept_3_4 103 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 137 252
  (Polychromatic418967fa.accept_13_11_7_5_1_2314 102 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 137 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 101 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 137 252 (accept_3_4 100 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 137 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 99 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 137 252
  (Polychromatic418967fa.accept_16_2_9_12_1_46 98 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 137 252 (accept_3_4 97 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 137 252 (Polychromatic418967fa.accept_15_6_2_12_1_885 96 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 137 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 95 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 137 252 (accept_3_4 94 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 137 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 93 137 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 137 252
  (Polychromatic418967fa.accept_11_4_5_10_1_926 92 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 137 252 (accept_3_4 91 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 137 252 (Polychromatic418967fa.accept_13_12_7_5_1_3147 90 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 137 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 89 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 137 252 (accept_3_4 88 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 137 252 (Polychromatic418967fa.accept_20_7_17_12_1_11156 87
  137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 137 252
  (Polychromatic418967fa.accept_20_6_17_12_1_8210 86 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 85 137 252 (accept_3_4 85 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 137 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 84 137 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 137 252 (Polychromatic418967fa.accept_11_6_5_10_1_2724 83 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 137 252 (accept_3_4 82 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 137 252
  (Polychromatic418967fa.accept_11_4_5_10_1_926 81 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 137 252 (Polychromatic418967fa.accept_13_2_7_5_1_3189 80 137 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 137 252 (accept_3_4 79 137 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 137 252 (Polychromatic418967fa.accept_15_3_2_12_1_2469 78 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 137 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 77 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 137 252 (accept_3_4 76 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 137 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 75 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 137 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 74 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 137 252 (accept_3_4 73 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 137 252 (Polychromatic418967fa.accept_11_6_5_10_1_2724 72 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 137 252
  (Polychromatic418967fa.accept_25_21_12_2_1_15337 71 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 137 252 (accept_3_4 70 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 69 137 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 69 137 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 137 252 (Polychromatic418967fa.accept_16_4_9_12_1_4829 68 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 137 252 (accept_3_4 67 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 137 252
  (Polychromatic418967fa.accept_15_6_2_12_1_885 66 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 137 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 65 137 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 137 252 (accept_3_4 64 137 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 137 252 (Polychromatic418967fa.accept_13_11_7_5_1_2314 63 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 137 252
  (Polychromatic418967fa.accept_20_2_17_12_1_5178 62 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 137 252 (accept_3_4 61 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 137 252 (Polychromatic418967fa.accept_22_16_5_10_1_10671 60 137 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 137 252 (Polychromatic418967fa.accept_10_9_7_2_1_887
  59 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 137 252 (accept_3_4 58
  137 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 137 252
  (Polychromatic418967fa.accept_22_13_5_10_1_15336 57 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 137 252 (Polychromatic418967fa.accept_16_8_9_12_1_1737 56 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 137 252 (accept_3_4 55 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 137 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 54 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 137 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 53 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 137 252 (accept_3_4 52 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 137 252 (Polychromatic418967fa.accept_13_12_7_5_1_3147 51 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 137 252 (Polychromatic418967fa.accept_11_6_5_10_1_2724 50 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 137 252 (accept_3_4 49 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 137 252 (Polychromatic418967fa.accept_11_4_5_10_1_926 48 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 137 252
  (Polychromatic418967fa.accept_17_13_1_14_1_1149 47 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 137 252 (accept_3_4 46 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 137 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 45 137 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 137 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 44 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 137 252 (accept_3_4 43 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 137 252
  (Polychromatic418967fa.accept_20_2_17_12_1_5178 42 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 137 252 (Polychromatic418967fa.accept_13_2_7_5_1_3189 41 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 137 252 (accept_3_4 40 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 137 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 39 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 137 252
  (Polychromatic418967fa.accept_13_12_7_5_1_3147 38 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 137 252 (accept_3_4 37 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 137 252 (Polychromatic418967fa.accept_15_6_2_12_1_885 36 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 137 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 35 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 137 252 (accept_3_4 34 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 137 252 (Polychromatic418967fa.accept_15_3_2_12_1_2469 33 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 137 252
  (Polychromatic418967fa.accept_24_8_17_12_1_15193 32 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 137 252 (accept_3_4 31 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 137 252 (Polychromatic418967fa.accept_17_13_1_14_1_1149 30 137 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 137 252 (Polychromatic418967fa.accept_8_5_1_4_1_628
  29 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 137 252 (accept_3_4 28
  137 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 137 252
  (Polychromatic418967fa.accept_17_10_1_14_1_489 27 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 137 252 (Polychromatic418967fa.accept_11_4_5_10_1_926 26 137 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 137 252 (accept_3_4 25 137 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 137 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 24 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 137 252
  (Polychromatic418967fa.accept_22_1_5_10_1_10706 23 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 137 252 (accept_3_4 22 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 137 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 21 137 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 137 252 (Polychromatic418967fa.accept_15_5_2_12_1_2543 20 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 137 252 (accept_3_4 19 137
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 137 252
  (Polychromatic418967fa.accept_15_3_2_12_1_2469 18 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 137 252 (Polychromatic418967fa.accept_11_6_5_10_1_2724 17 137 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 137 252 (accept_3_4 16 137 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 137 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 15 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 137 252
  (Polychromatic418967fa.accept_10_4_7_2_1_211 14 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 137 252 (accept_3_4 13 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 137 252 (Polychromatic418967fa.accept_13_12_7_5_1_3147 12 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 137 252 (Polychromatic418967fa.accept_13_11_7_5_1_2314 11 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 137 252 (accept_3_4 10 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 137 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 9 137 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 137 252
  (Polychromatic418967fa.accept_16_8_9_12_1_1737 8 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 137 252 (accept_3_4 7 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  137 252 (Polychromatic418967fa.accept_11_6_5_10_1_2724 6 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 137 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 5 137 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 137 252 (accept_3_4 4 137 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 137 252 (Polychromatic418967fa.accept_15_3_2_12_1_2469 3 137 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 137 252
  (Polychromatic418967fa.accept_13_2_7_5_1_3189 2 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 137 252 (accept_3_4 1 137 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 137
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 117 136 252 (Eq.refl Bool.true) (allA_succ_of_gcd 116 136 252 4 29 34 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 136 252
  (Polychromatic418967fa.accept_11_5_4_10_1_524 115 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 136 252 2 57 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 136 252 (accept_3_5 113 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 136 252 4 28 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 136 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 111 136 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 136 252 2 55 68 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 136 252
  (Polychromatic418967fa.accept_15_4_1_12_1_914 109 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 136 252 4 27 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 136 252 (accept_3_5 107 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 136 252 2 53 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 105 136 252 (Polychromatic418967fa.accept_13_1_6_5_1_1610 105 136 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 136 252 4 26 34 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 136 252
  (Polychromatic418967fa.accept_13_12_6_5_1_2335 103 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 136 252 2 51 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 136 252 (accept_3_5 101 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 136 252 4 25 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 136 252 (Polychromatic418967fa.accept_16_3_8_12_1_2736 99 136 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 136 252 2 49 68 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 136 252
  (Polychromatic418967fa.accept_16_1_8_12_1_405 97 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 136 252 4 24 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 136 252 (accept_3_5 95 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 136 252 2 47 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 136 252 (Polychromatic418967fa.accept_11_5_4_10_1_524 93 136 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 136 252 4 23 34 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 136 252
  (Polychromatic418967fa.accept_10_1_6_2_1_867 91 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 136 252 2 45 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 136 252 (accept_3_5 89 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 136 252 4 22 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 136 252 (Polychromatic418967fa.accept_16_7_8_12_1_4902 87 136 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 136 252 2 43 68 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 136 252
  (Polychromatic418967fa.accept_16_5_8_12_1_1766 85 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 136 252 4 21 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 136 252 (accept_3_5 83 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 136 252 2 41 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 136 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 81 136 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 136 252 4 20 34 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 136 252
  (Polychromatic418967fa.accept_13_1_6_5_1_1610 79 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 136 252 2 39 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 136 252 (accept_3_5 77 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 136 252 4 19 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 136 252 (Polychromatic418967fa.accept_13_10_6_5_1_2297 75 136 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 136 252 2 37 68 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 136 252
  (Polychromatic418967fa.accept_15_13_1_12_1_1638 73 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 72 136 252 4 18 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 71 136 252 (accept_3_5 71 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 136 252 2 35 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 136 252 (Polychromatic418967fa.accept_13_4_6_5_1_2333 69 136 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 136 252 4 17 34 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 136 252
  (Polychromatic418967fa.accept_16_3_8_12_1_2736 67 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 136 252 2 33 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 136 252 (accept_3_5 65 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 136 252 4 16 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 136 252 (Polychromatic418967fa.accept_13_11_6_5_1_2339 63 136 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 136 252 2 31 68 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 136 252
  (Polychromatic418967fa.accept_10_1_6_2_1_867 61 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 136 252 4 15 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 136 252 (accept_3_5 59 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 136 252 2 29 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 136 252 (Polychromatic418967fa.accept_16_9_8_12_1_979 57 136 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 136 252 4 14 34 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 136 252
  (Polychromatic418967fa.accept_13_3_6_5_1_2336 55 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 136 252 2 27 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 136 252 (accept_3_5 53 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 136 252 4 13 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 136 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 51 136 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 136 252 2 25 68 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 136 252
  (Polychromatic418967fa.accept_11_5_4_10_1_524 49 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 136 252 4 12 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 136 252 (accept_3_5 47 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 136 252 2 23 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 136 252 (Polychromatic418967fa.accept_16_13_8_12_1_2723 45 136 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 136 252 4 11 34 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 136 252
  (Polychromatic418967fa.accept_13_4_6_5_1_2333 43 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 136 252 2 21 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 136 252 (accept_3_5 41 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 136 252 4 10 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 136 252 (Polychromatic418967fa.accept_16_7_8_12_1_4902 39 136 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 136 252 2 19 68 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 136 252
  (Polychromatic418967fa.accept_13_11_6_5_1_2339 37 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 136 252 4 9 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 136 252 (accept_3_5 35 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34
  136 252 2 17 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 33 136 252 (Polychromatic418967fa.accept_16_1_8_12_1_405 33 136 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 136 252 4 8 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 136 252 (Polychromatic418967fa.accept_10_1_6_2_1_867
  31 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 136 252 2 15 68 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 136 252
  (accept_3_5 29 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 136 252 4 7 34 63 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 136 252
  (Polychromatic418967fa.accept_11_5_4_10_1_524 27 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 136 252 2 13 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 136 252 (Polychromatic418967fa.accept_13_12_6_5_1_2335 25 136 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 136 252 4 6 34 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 136 252 (accept_3_5 23 136 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 136 252 2 11 68 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 136 252
  (Polychromatic418967fa.accept_10_1_6_2_1_867 21 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 136 252 4 5 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 136 252 (Polychromatic418967fa.accept_15_4_1_12_1_914 19 136 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 136 252 2 9 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 136 252 (accept_3_5 17 136 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 16 136 252 4 4 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 136 252 (Polychromatic418967fa.accept_16_15_8_12_1_2737 15 136
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 136 252 2 7 68 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 136 252
  (Polychromatic418967fa.accept_15_13_1_12_1_1638 13 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 136 252 4 3 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 136 252 (accept_3_5 11 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 136 252 2 5 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 136 252 (Polychromatic418967fa.accept_16_9_8_12_1_979 9 136 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 136 252 4 2 34 63 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 136 252 (Polychromatic418967fa.accept_16_7_8_12_1_4902
  7 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 136 252 2 3 68 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 136 252 (accept_3_5 5
  136 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 136 252 4 1 34 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 136 252
  (Polychromatic418967fa.accept_13_3_6_5_1_2336 3 136 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 136 252 2 1 68 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 136 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 1 136 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 136
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 118 135 252 (Eq.refl Bool.true) (allA_succ_of_gcd 117 135 252 9 13 15 28 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 116 135 252
  (Polychromatic418967fa.accept_16_4_7_12_1_2734 116 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 115 135 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 115 135 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 114 135 252 3 38 45 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 135 252
  (Polychromatic418967fa.accept_10_3_5_2_1_38 113 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 135 252 (Polychromatic418967fa.accept_19_17_2_5_1_7085 112 135 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 111 135 252 3 37 45 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 110 135 252
  (Polychromatic418967fa.accept_17_8_16_14_1_4261 110 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 135 252 (Polychromatic418967fa.accept_19_14_2_5_1_9949 109 135 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 135 252 9 12 15 28 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 135 252
  (Polychromatic418967fa.accept_8_3_7_4_1_42 107 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 135 252 (Polychromatic418967fa.accept_11_7_3_10_1_1461 106 135 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 105 135 252 3 35 45 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 104 135 252
  (Polychromatic418967fa.accept_16_8_7_12_1_7207 104 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 135 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 103 135 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 135 252 3 34 45 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 135 252
  (Polychromatic418967fa.accept_16_5_7_12_1_7206 101 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 135 252 (Polychromatic418967fa.accept_16_4_7_12_1_2734 100 135 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 99 135 252 9 11 15 28 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 135 252
  (Polychromatic418967fa.accept_10_8_5_2_1_881 98 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 135 252 (Polychromatic418967fa.accept_10_7_5_2_1_880 97 135 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 135 252 3 32 45 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 135 252 (Polychromatic418967fa.accept_11_7_3_10_1_1461
  95 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 135 252
  (Polychromatic418967fa.accept_19_18_2_5_1_5682 94 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 93 135 252 3 31 45 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 92 135 252 (Polychromatic418967fa.accept_19_16_2_5_1_5681 92 135 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 135 252
  (Polychromatic418967fa.accept_8_3_7_4_1_42 91 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 135 252 9 10 15 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 135 252 (Polychromatic418967fa.accept_24_17_15_12_1_15335 89 135 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 135 252
  (Polychromatic418967fa.accept_10_8_5_2_1_881 88 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 135 252 3 29 45 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 135 252 (Polychromatic418967fa.accept_19_10_2_5_1_3059 86 135 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 135 252
  (Polychromatic418967fa.accept_16_5_7_12_1_7206 85 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 135 252 3 28 45 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 135 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 83 135 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 135 252
  (Polychromatic418967fa.accept_16_2_7_12_1_3793 82 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 135 252 9 9 15 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 80 135 252 (Polychromatic418967fa.accept_19_4_2_5_1_5677 80 135 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 135 252 (Polychromatic418967fa.accept_17_11_16_14_1_6760 79
  135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 135 252 3 26 45 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 135 252
  (Polychromatic418967fa.accept_10_7_5_2_1_880 77 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 135 252 (Polychromatic418967fa.accept_17_8_16_14_1_4261 76 135 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 135 252 3 25 45 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 135 252
  (Polychromatic418967fa.accept_19_17_2_5_1_7085 74 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 135 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 73 135 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 135 252 9 8 15 28 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 135 252 (Polychromatic418967fa.accept_19_14_2_5_1_9949
  71 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 135 252
  (Polychromatic418967fa.accept_17_2_16_14_1_2116 70 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 69 135 252 3 23 45 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 68 135 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 68 135 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 135 252
  (Polychromatic418967fa.accept_8_3_7_4_1_42 67 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 135 252 3 22 45 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 135 252 (Polychromatic418967fa.accept_19_8_2_5_1_5678 65 135 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 135 252
  (Polychromatic418967fa.accept_19_7_2_5_1_5680 64 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 135 252 9 7 15 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 135 252 (Polychromatic418967fa.accept_11_7_3_10_1_1461 62 135 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 135 252 (Polychromatic418967fa.accept_19_4_2_5_1_5677 61 135
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 135 252 3 20 45 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 135 252
  (Polychromatic418967fa.accept_8_3_7_4_1_42 59 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 135 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 58 135 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 135 252 3 19 45 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 135 252 (Polychromatic418967fa.accept_16_8_7_12_1_7207
  56 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 135 252
  (Polychromatic418967fa.accept_19_17_2_5_1_7085 55 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 135 252 9 6 15 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 135 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 53 135 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 135 252 (Polychromatic418967fa.accept_16_4_7_12_1_2734 52 135
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 135 252 3 17 45 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 135 252
  (Polychromatic418967fa.accept_16_2_7_12_1_3793 50 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 135 252 (Polychromatic418967fa.accept_17_15_16_14_1_4291 49 135 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 135 252 3 16 45 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 135 252
  (Polychromatic418967fa.accept_10_7_5_2_1_880 47 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 135 252 (Polychromatic418967fa.accept_19_8_2_5_1_5678 46 135 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 135 252 9 5 15 28 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 135 252
  (Polychromatic418967fa.accept_23_21_20_22_1_15256 44 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 135 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 43 135 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 135 252 3 14 45 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 135 252
  (Polychromatic418967fa.accept_19_3_2_5_1_5679 41 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 135 252 (Polychromatic418967fa.accept_11_7_3_10_1_1461 40 135 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 135 252 3 13 45 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 135 252 (Polychromatic418967fa.accept_10_8_5_2_1_881
  38 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 135 252
  (Polychromatic418967fa.accept_10_7_5_2_1_880 37 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 135 252 9 4 15 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 135 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 35 135 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 135 252 (Polychromatic418967fa.accept_16_2_7_12_1_3793 34 135
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 135 252 3 11 45 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 135 252
  (Polychromatic418967fa.accept_17_15_16_14_1_4291 32 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 135 252 (Polychromatic418967fa.accept_25_6_10_2_1_11777 31 135 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 135 252 3 10 45 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 135 252
  (Polychromatic418967fa.accept_11_7_3_10_1_1461 29 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 135 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 28 135 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 135 252 9 3 15 28 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 135 252 (Polychromatic418967fa.accept_19_7_2_5_1_5680
  26 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 135 252
  (Polychromatic418967fa.accept_17_8_16_14_1_4261 25 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 24 135 252 3 8 45 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 23 135 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 23 135 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 135 252
  (Polychromatic418967fa.accept_19_3_2_5_1_5679 22 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 135 252 3 7 45 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 135 252 (Polychromatic418967fa.accept_16_4_7_12_1_2734 20 135 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 135 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 19 135 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 135 252 9 2 15 28 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 135 252
  (Polychromatic418967fa.accept_10_7_5_2_1_880 17 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 135 252 (Polychromatic418967fa.accept_19_16_2_5_1_5681 16 135 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 135 252 3 5 45 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 135 252 (Polychromatic418967fa.accept_19_14_2_5_1_9949
  14 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 135 252
  (Polychromatic418967fa.accept_10_3_5_2_1_38 13 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 135 252 3 4 45 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 135 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 11 135 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 135 252 (Polychromatic418967fa.accept_19_10_2_5_1_3059 10 135
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 135 252 9 1 15 28 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 135 252
  (Polychromatic418967fa.accept_10_8_5_2_1_881 8 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 135 252 (Polychromatic418967fa.accept_10_7_5_2_1_880 7 135 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 135 252 3 2 45 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 135 252 (Polychromatic418967fa.accept_16_5_7_12_1_7206 5 135 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 135 252
  (Polychromatic418967fa.accept_16_4_7_12_1_2734 4 135 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 135 252 3 1 45 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 135 252 (Polychromatic418967fa.accept_16_2_7_12_1_3793 2 135 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 135 252 (Polychromatic418967fa.accept_24_1_15_12_1_10207 1 135
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 135
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 119 134 252 (Eq.refl Bool.true) (allA_succ_of_gcd 118 134 252 2 59 67 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 117 134 252
  (Polychromatic418967fa.accept_10_7_4_2_1_903 117 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 116 134 252 2 58 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 115 134 252 (accept_3_4 115 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 134 252 2 57 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 134 252 (Polychromatic418967fa.accept_13_9_4_5_1_1651 113 134 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 134 252 2 56 67 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 111 134 252
  (Polychromatic418967fa.accept_11_1_2_10_1_1426 111 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 110 134 252 2 55 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 109 134 252 (accept_3_4 109 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 134 252 2 54 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 134 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 107 134 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 134 252 2 53 67 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 134 252
  (Polychromatic418967fa.accept_13_1_4_5_1_113 105 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 134 252 2 52 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 134 252 (accept_3_4 103 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 134 252 2 51 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 134 252 (Polychromatic418967fa.accept_13_10_4_5_1_2331 101 134 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 134 252 2 50 67 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 134 252
  (Polychromatic418967fa.accept_15_9_14_12_1_913 99 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 134 252 2 49 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 134 252 (accept_3_4 97 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 134 252 2 48 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 134 252 (Polychromatic418967fa.accept_23_3_19_22_1_15334 95 134 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 134 252 2 47 67 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 134 252
  (Polychromatic418967fa.accept_13_2_4_5_1_3152 93 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 134 252 2 46 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 134 252 (accept_3_4 91 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 134 252 2 45 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 134 252 (Polychromatic418967fa.accept_11_1_2_10_1_1426 89 134 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 134 252 2 44 67 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 134 252
  (Polychromatic418967fa.accept_10_7_4_2_1_903 87 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 134 252 2 43 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 134 252 (accept_3_4 85 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 134 252 2 42 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 134 252 (Polychromatic418967fa.accept_27_2_26_9_1_11513 83 134 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 134 252 2 41 67 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 134 252
  (Polychromatic418967fa.accept_25_6_9_2_1_11761 81 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 134 252 2 40 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 134 252 (accept_3_4 79 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 134 252 2 39 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 134 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 77 134 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 134 252 2 38 67 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 134 252
  (Polychromatic418967fa.accept_13_10_4_5_1_2331 75 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 134 252 2 37 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 134 252 (accept_3_4 73 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 134 252 2 36 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 134 252 (Polychromatic418967fa.accept_13_6_4_5_1_2330 71 134 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 134 252 2 35 67 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 134 252
  (Polychromatic418967fa.accept_15_9_14_12_1_913 69 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 134 252 2 34 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 134 252 (accept_3_4 67 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 134 252 2 33 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 134 252 (Polychromatic418967fa.accept_22_21_2_10_1_10682 65 134 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 134 252 2 32 67 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 134 252
  (Polychromatic418967fa.accept_17_12_15_14_1_6746 63 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 62 134 252 2 31 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 61 134 252 (accept_3_4 61 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 134 252 2 30 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 134 252 (Polychromatic418967fa.accept_27_5_26_9_1_11486 59 134 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 134 252 2 29 67 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 134 252
  (Polychromatic418967fa.accept_10_7_4_2_1_903 57 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 134 252 2 28 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 134 252 (accept_3_4 55 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 134 252 2 27 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 134 252 (Polychromatic418967fa.accept_13_1_4_5_1_113 53 134 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 134 252 2 26 67 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 134 252
  (Polychromatic418967fa.accept_13_12_4_5_1_1637 51 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 134 252 2 25 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 134 252 (accept_3_4 49 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 134 252 2 24 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 134 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 47 134 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 134 252 2 23 67 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 134 252
  (Polychromatic418967fa.accept_11_1_2_10_1_1426 45 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 134 252 2 22 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 134 252 (accept_3_4 43 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 134 252 2 21 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 134 252 (Polychromatic418967fa.accept_13_2_4_5_1_3152 41 134 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 134 252 2 20 67 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 134 252
  (Polychromatic418967fa.accept_15_9_14_12_1_913 39 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 134 252 2 19 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 134 252 (accept_3_4 37 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 134 252 2 18 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 134 252 (Polychromatic418967fa.accept_13_9_4_5_1_1651 35 134 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 134 252 2 17 67 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 134 252
  (Polychromatic418967fa.accept_17_16_15_14_1_6747 33 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 32 134 252 2 16 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 31 134 252 (accept_3_4 31 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 134 252 2 15 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 134 252 (Polychromatic418967fa.accept_17_12_15_14_1_6746 29 134 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 134 252 2 14 67 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 134 252
  (Polychromatic418967fa.accept_10_7_4_2_1_903 27 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 134 252 2 13 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 134 252 (accept_3_4 25 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 134 252 2 12 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 134 252 (Polychromatic418967fa.accept_11_1_2_10_1_1426 23 134 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 134 252 2 11 67 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 134 252
  (Polychromatic418967fa.accept_22_21_2_10_1_10682 21 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 20 134 252 2 10 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 19 134 252 (accept_3_4 19 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 134 252 2 9 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 134 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 17 134 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 134 252 2 8 67 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 134 252
  (Polychromatic418967fa.accept_13_2_4_5_1_3152 15 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 134 252 2 7 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 134 252 (accept_3_4 13 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 134 252 2 6 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 134 252 (Polychromatic418967fa.accept_15_11_14_12_1_2458 11 134 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 134 252 2 5 67 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 134 252
  (Polychromatic418967fa.accept_13_9_4_5_1_1651 9 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 134 252 2 4 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 134 252 (accept_3_4 7 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 134
  252 2 3 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  134 252 (Polychromatic418967fa.accept_22_5_2_10_1_10683 5 134 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 134 252 2 2 67 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 134 252 (Polychromatic418967fa.accept_17_3_15_14_1_4219 3 134 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 134 252 2 1 67 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 134 252 (accept_3_4 1 134 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 134
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 120 133 252 (Eq.refl Bool.true) (allA_succ_of_gcd 119 133 252 7 17 19 36 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 118 133 252
  (Polychromatic418967fa.accept_13_1_3_5_1_140 118 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 117 133 252 (Polychromatic418967fa.accept_25_17_8_2_1_15333 117 133 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 133 252 (accept_3_5 116 133 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 115 133 252 (Polychromatic418967fa.accept_10_5_3_2_1_899 115 133 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 133 252
  (Polychromatic418967fa.accept_24_18_13_12_1_6679 114 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 133 252 (accept_3_5 113 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 133 252 7 16 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 133 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 111 133 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 133 252 (accept_3_5 110 133 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 133 252 (Polychromatic418967fa.accept_23_17_18_22_1_15332 109
  133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 133 252
  (Polychromatic418967fa.accept_11_9_1_10_1_920 108 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 133 252 (accept_3_5 107 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 133 252 (Polychromatic418967fa.accept_13_2_3_5_1_2294 106 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 105 133 252 7 15 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 104 133 252 (accept_3_5 104 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 133 252 (Polychromatic418967fa.accept_16_7_5_12_1_4824 103 133 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 133 252
  (Polychromatic418967fa.accept_13_11_3_5_1_982 102 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 133 252 (accept_3_5 101 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 133 252 (Polychromatic418967fa.accept_13_9_3_5_1_1605 100 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 133 252 (Polychromatic418967fa.accept_13_8_3_5_1_1636 99 133 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 133 252 7 14 19 36 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 133 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 97 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 96 133 252 (Polychromatic418967fa.accept_23_4_18_22_1_8773 96 133 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 133 252 (accept_3_5 95 133 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 133 252 (Polychromatic418967fa.accept_25_19_8_2_1_15331 94 133 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 133 252
  (Polychromatic418967fa.accept_13_2_3_5_1_2294 93 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 133 252 (accept_3_5 92 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 91
  133 252 7 13 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 90 133 252 (Polychromatic418967fa.accept_11_2_1_10_1_196 90 133 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 133 252 (accept_3_5 89 133 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 133 252 (Polychromatic418967fa.accept_16_8_5_12_1_3812 88 133 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 133 252
  (Polychromatic418967fa.accept_13_9_3_5_1_1605 87 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 133 252 (accept_3_5 86 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 133 252 (Polychromatic418967fa.accept_10_5_3_2_1_899 85 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 84 133 252 7 12 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 83 133 252 (accept_3_5 83 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 133 252 (Polychromatic418967fa.accept_25_7_8_2_1_11784 82 133 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 133 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 81 133 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 133 252 (accept_3_5 80 133 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 133 252 (Polychromatic418967fa.accept_11_2_1_10_1_196
  79 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 133 252
  (Polychromatic418967fa.accept_15_3_13_12_1_348 78 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 77 133 252 7 11 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 76 133 252 (Polychromatic418967fa.accept_13_11_3_5_1_982 76 133 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 133 252
  (Polychromatic418967fa.accept_10_5_3_2_1_899 75 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 133 252 (accept_3_5 74 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 133 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 73 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 133 252 (Polychromatic418967fa.accept_16_8_5_12_1_3812 72 133 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 133 252 (accept_3_5 71 133 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 133 252 7 10 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 133 252
  (Polychromatic418967fa.accept_25_19_8_2_1_15331 69 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 133 252 (accept_3_5 68 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 133 252 (Polychromatic418967fa.accept_13_2_3_5_1_2294 67 133 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 133 252 (Polychromatic418967fa.accept_13_1_3_5_1_140 66 133
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 133 252 (accept_3_5 65 133
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 133 252
  (Polychromatic418967fa.accept_11_9_1_10_1_920 64 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 133 252 7 9 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 133 252 (accept_3_5 62 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 133 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 61 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 133 252 (Polychromatic418967fa.accept_13_8_3_5_1_1636 60 133 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 133 252 (accept_3_5 59 133 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 133 252 (Polychromatic418967fa.accept_13_6_3_5_1_3167 58 133
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 133 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 57 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 133 252 7 8 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 55 133 252 (Polychromatic418967fa.accept_10_5_3_2_1_899 55 133 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 133 252 (Polychromatic418967fa.accept_13_2_3_5_1_2294 54 133
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 133 252 (accept_3_5 53 133
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 133 252
  (Polychromatic418967fa.accept_16_4_5_12_1_2749 52 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 133 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 51 133 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 133 252 (accept_3_5 50 133 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 49 133 252 7 7 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 48 133 252 (Polychromatic418967fa.accept_13_9_3_5_1_1605 48 133 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 133 252 (accept_3_5 47 133 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 133 252 (Polychromatic418967fa.accept_11_2_1_10_1_196 46 133
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 133 252
  (Polychromatic418967fa.accept_10_5_3_2_1_899 45 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 133 252 (accept_3_5 44 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 133 252 (Polychromatic418967fa.accept_20_3_13_12_1_5218 43 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 42 133 252 7 6 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 41 133 252 (accept_3_5 41 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 133 252 (Polychromatic418967fa.accept_13_1_3_5_1_140 40 133 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 133 252 (Polychromatic418967fa.accept_16_7_5_12_1_4824 39 133
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 133 252 (accept_3_5 38 133
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 133 252
  (Polychromatic418967fa.accept_13_11_3_5_1_982 37 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 133 252 (Polychromatic418967fa.accept_16_4_5_12_1_2749 36 133 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 35 133 252 7 5 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 34 133 252 (Polychromatic418967fa.accept_13_8_3_5_1_1636
  34 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 133 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 33 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 133 252 (accept_3_5 32 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 133 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 31 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 133 252 (Polychromatic418967fa.accept_20_10_13_12_1_9726 30 133 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 133 252 (accept_3_5 29 133 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 133 252 7 4 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 133 252 (Polychromatic418967fa.accept_13_1_3_5_1_140
  27 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 133 252 (accept_3_5 26
  133 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 133 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 25 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 133 252 (Polychromatic418967fa.accept_11_2_1_10_1_196 24 133 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 133 252 (accept_3_5 23 133 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 133 252 (Polychromatic418967fa.accept_13_9_3_5_1_1605 22 133 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 133 252 7 3 19 36 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 133 252 (accept_3_5 20 133 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 133 252 (Polychromatic418967fa.accept_13_6_3_5_1_3167
  19 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 133 252
  (Polychromatic418967fa.accept_15_3_13_12_1_348 18 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 133 252 (accept_3_5 17 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 133 252 (Polychromatic418967fa.accept_15_1_13_12_1_347 16 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 133 252 (Polychromatic418967fa.accept_10_5_3_2_1_899 15 133 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 133 252 7 2 19 36 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 133 252
  (Polychromatic418967fa.accept_11_2_1_10_1_196 13 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 133 252 (Polychromatic418967fa.accept_29_12_17_20_1_15330 12 133 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 133 252 (accept_3_5 11 133 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 133 252 (Polychromatic418967fa.accept_15_10_13_12_1_3384 10 133 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 133 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 9 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 133 252 (accept_3_5 8 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 7 133
  252 7 1 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 6
  133 252 (Polychromatic418967fa.accept_13_6_3_5_1_3167 6 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 133 252 (accept_3_5 5 133 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 133 252 (Polychromatic418967fa.accept_16_4_5_12_1_2749 4 133 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 133 252 (Polychromatic418967fa.accept_15_3_13_12_1_348 3 133
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 133 252 (accept_3_5 2 133 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 133 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 1
  133 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 133
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 121 132 252 (Eq.refl Bool.true) (allA_succ_of_gcd 120 132 252 12 10 11 21 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 119 132 252
  (Polychromatic418967fa.accept_16_7_4_12_1_1806 119 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 118 132 252 2 59 66 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 117 132 252 3 39 44 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 116 132 252 4 29 33 63 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 132 252
  (Polychromatic418967fa.accept_16_3_4_12_1_3799 115 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 114 132 252 6 19 22 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 113 132 252 (Polychromatic418967fa.accept_13_9_2_5_1_2310 113 132 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 132 252 4 28 33 63 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 111 132 252 3 37 44 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 110 132 252 2 55 66
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 132 252
  (Polychromatic418967fa.accept_16_13_4_12_1_1805 109 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 108 132 252 12 9 11 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 107 132 252 (Polychromatic418967fa.accept_13_3_2_5_1_1632 107 132 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 132 252 2 53 66 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 105 132 252 3 35 44 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 104 132 252 4 26 33
  63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 132 252
  (Polychromatic418967fa.accept_13_12_2_5_1_1634 103 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 132 252 6 17 22 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 132 252 (Polychromatic418967fa.accept_13_10_2_5_1_1633 101 132 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 132 252 4 25 33 63 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 99 132 252 3 33 44 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 98 132 252 2 49 66
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 132 252
  (Polychromatic418967fa.accept_16_1_4_12_1_376 97 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 132 252 12 8 11 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 132 252 (Polychromatic418967fa.accept_13_4_2_5_1_4045 95 132 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 132 252 2 47 66 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 93 132 252 3 31 44 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 92 132 252 4 23 33 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 132 252
  (Polychromatic418967fa.accept_16_11_4_12_1_1760 91 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 90 132 252 6 15 22 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 89 132 252 (Polychromatic418967fa.accept_16_9_4_12_1_4896 89 132 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 132 252 4 22 33 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 132 252 3 29 44 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 132 252 2 43 66 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 132 252
  (Polychromatic418967fa.accept_13_7_2_5_1_2344 85 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 132 252 12 7 11 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 132 252 (Polychromatic418967fa.accept_16_3_4_12_1_3799 83 132 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 132 252 2 41 66 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 132 252 3 27 44 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 132 252 4 20 33 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 132 252
  (Polychromatic418967fa.accept_16_15_4_12_1_2731 79 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 78 132 252 6 13 22 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 77 132 252 (Polychromatic418967fa.accept_13_12_2_5_1_1634 77 132 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 132 252 4 19 33 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 132 252 3 25 44 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 132 252 2 37 66 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 132 252
  (Polychromatic418967fa.accept_16_9_4_12_1_4896 73 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 132 252 12 6 11 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 132 252 (Polychromatic418967fa.accept_16_7_4_12_1_1806 71 132 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 132 252 2 35 66 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 132 252 3 23 44 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 132 252 4 17 33 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 132 252
  (Polychromatic418967fa.accept_16_3_4_12_1_3799 67 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 132 252 6 11 22 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 132 252 (Polychromatic418967fa.accept_16_1_4_12_1_376 65 132 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 132 252 4 16 33 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 132 252 3 21 44 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 132 252 2 31 66 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 132 252
  (Polychromatic418967fa.accept_13_9_2_5_1_2310 61 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 132 252 12 5 11 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 132 252 (Polychromatic418967fa.accept_13_7_2_5_1_2344 59 132 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 132 252 2 29 66 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 132 252 3 19 44 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 132 252 4 14 33 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 132 252
  (Polychromatic418967fa.accept_13_3_2_5_1_1632 55 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 132 252 6 9 22 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 132 252 (Polychromatic418967fa.accept_16_5_4_12_1_3800 53 132 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 132 252 4 13 33 63 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 132 252 3 17 44 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 132 252 2 25 66 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 132 252
  (Polychromatic418967fa.accept_13_10_2_5_1_1633 49 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 132 252 12 4 11 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 132 252 (Polychromatic418967fa.accept_16_15_4_12_1_2731 47 132 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 132 252 2 23 66 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 132 252 3 15 44 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 132 252 4 11 33 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 132 252
  (Polychromatic418967fa.accept_13_4_2_5_1_4045 43 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 132 252 6 7 22 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 132 252 (Polychromatic418967fa.accept_16_9_4_12_1_4896 41 132 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 132 252 4 10 33 63 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 132 252 3 13 44 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 132 252 2 19 66 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 132 252
  (Polychromatic418967fa.accept_16_5_4_12_1_3800 37 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 132 252 12 3 11 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 132 252 (Polychromatic418967fa.accept_13_9_2_5_1_2310 35 132 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 132 252 2 17 66 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 132 252 3 11 44 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 132 252 4 8 33 63 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 132 252
  (Polychromatic418967fa.accept_16_15_4_12_1_2731 31 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 30 132 252 6 5 22 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 132 252 (Polychromatic418967fa.accept_13_3_2_5_1_1632 29 132 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 132 252 4 7 33 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 132 252 3 9 44 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 132 252 2 13 66 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 132 252
  (Polychromatic418967fa.accept_13_12_2_5_1_1634 25 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 132 252 12 2 11 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 132 252 (Polychromatic418967fa.accept_13_10_2_5_1_1633 23 132 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 132 252 2 11 66 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 132 252 3 7 44 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 132 252 4 5 33 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 132 252
  (Polychromatic418967fa.accept_16_3_4_12_1_3799 19 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 132 252 6 3 22 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 132 252 (Polychromatic418967fa.accept_13_4_2_5_1_4045 17 132 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 132 252 4 4 33 63 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 132 252 3 5 44 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 132 252 2 7 66 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 132 252
  (Polychromatic418967fa.accept_16_13_4_12_1_1805 13 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 132 252 12 1 11 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 132 252 (Polychromatic418967fa.accept_16_11_4_12_1_1760 11 132 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 132 252 2 5 66 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 132 252 3 3 44 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 132 252 4 2 33 63 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 132 252
  (Polychromatic418967fa.accept_13_7_2_5_1_2344 7 132 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 132 252 6 1 22 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 132 252 (Polychromatic418967fa.accept_16_5_4_12_1_3800 5 132 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 132 252 4 1 33 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 132 252 3 1 44 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 132 252 2 1 66 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 132 252 (Polychromatic418967fa.accept_16_1_4_12_1_376 1 132 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 132
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 122 131 252 (Eq.refl Bool.true) (allA_succ_of_accept 121 131 252 (accept_3_4 121 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 131 252 (Polychromatic418967fa.accept_13_3_1_5_1_499 120 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 131 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 119 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 131 252 (accept_3_4 118 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 131 252 (Polychromatic418967fa.accept_17_15_12_14_1_2087 117 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 116 131 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 116 131 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 131 252 (accept_3_4 115 131 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 131 252
  (Polychromatic418967fa.accept_24_18_11_12_1_10310 114 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 131 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 113 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 131 252 (accept_3_4 112 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 131 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 111 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 131 252
  (Polychromatic418967fa.accept_13_6_1_5_1_3988 110 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 131 252 (accept_3_4 109 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 131 252 (Polychromatic418967fa.accept_13_4_1_5_1_1628 108 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 131 252 (Polychromatic418967fa.accept_13_3_1_5_1_499 107 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 131 252 (accept_3_4 106 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 131 252 (Polychromatic418967fa.accept_16_9_3_12_1_1802 105
  131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 131 252
  (Polychromatic418967fa.accept_15_14_11_12_1_4440 104 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 131 252 (accept_3_4 103 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 102 131 252 (Polychromatic418967fa.accept_19_7_17_5_1_3081 102 131 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 131 252
  (Polychromatic418967fa.accept_20_1_11_12_1_2467 101 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 131 252 (accept_3_4 100 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 131 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 99 131 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 131 252 (Polychromatic418967fa.accept_15_8_11_12_1_1626 98 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 131 252 (accept_3_4 97 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 131 252
  (Polychromatic418967fa.accept_10_6_1_2_1_874 96 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 131 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 95 131 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 131 252 (accept_3_4 94 131 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 131 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 93 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 131 252
  (Polychromatic418967fa.accept_24_20_11_12_1_15217 92 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 91 131 252 (accept_3_4 91 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 90 131 252 (Polychromatic418967fa.accept_13_12_1_5_1_1650 90 131 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 131 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 89 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 131 252 (accept_3_4 88 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 131 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 87 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 131 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 86 131 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 131 252 (accept_3_4 85 131 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 131 252 (Polychromatic418967fa.accept_13_6_1_5_1_3988 84 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 131 252
  (Polychromatic418967fa.accept_10_3_1_2_1_521 83 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 131 252 (accept_3_4 82 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 131 252 (Polychromatic418967fa.accept_13_3_1_5_1_499 81 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 131 252 (Polychromatic418967fa.accept_22_14_21_10_1_13737 80 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 131 252 (accept_3_4 79 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 131 252 (Polychromatic418967fa.accept_19_2_17_5_1_5643 78 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 131 252
  (Polychromatic418967fa.accept_13_12_1_5_1_1650 77 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 131 252 (accept_3_4 76 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 131 252 (Polychromatic418967fa.accept_19_18_17_5_1_4343 75 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 131 252 (Polychromatic418967fa.accept_13_9_1_5_1_964 74 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 131 252 (accept_3_4 73 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 131 252 (Polychromatic418967fa.accept_16_8_3_12_1_1819 72 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 131 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 71 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 131 252 (accept_3_4 70 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 131 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 69 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 131 252 (Polychromatic418967fa.accept_13_3_1_5_1_499 68 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 131 252 (accept_3_4 67 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 131 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 66 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 131 252
  (Polychromatic418967fa.accept_25_15_6_2_1_15329 65 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 131 252 (accept_3_4 64 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 131 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 63 131 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 131 252 (Polychromatic418967fa.accept_17_11_12_14_1_5431 62
  131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 131 252 (accept_3_4 61
  131 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 131 252
  (Polychromatic418967fa.accept_13_8_1_5_1_3176 60 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 131 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 59 131 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 131 252 (accept_3_4 58 131 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 131 252 (Polychromatic418967fa.accept_16_9_3_12_1_1802 57 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 131 252
  (Polychromatic418967fa.accept_10_6_1_2_1_874 56 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 131 252 (accept_3_4 55 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 131 252 (Polychromatic418967fa.accept_24_6_11_12_1_15216 54 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 53 131 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 53 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 131 252 (accept_3_4 52 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 131 252 (Polychromatic418967fa.accept_13_12_1_5_1_1650 51 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 131 252
  (Polychromatic418967fa.accept_19_12_17_5_1_5702 50 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 131 252 (accept_3_4 49 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 131 252 (Polychromatic418967fa.accept_13_9_1_5_1_964 48 131 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 131 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 47 131 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 131 252 (accept_3_4 46 131 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 131 252 (Polychromatic418967fa.accept_13_6_1_5_1_3988
  45 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 131 252
  (Polychromatic418967fa.accept_15_14_11_12_1_4440 44 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 131 252 (accept_3_4 43 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 131 252 (Polychromatic418967fa.accept_13_3_1_5_1_499 42 131 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 131 252 (Polychromatic418967fa.accept_16_9_3_12_1_1802 41 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 131 252 (accept_3_4 40 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 131 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 39 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 131 252 (Polychromatic418967fa.accept_13_12_1_5_1_1650 38 131 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 131 252 (accept_3_4 37 131 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 131 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 36 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 131 252
  (Polychromatic418967fa.accept_13_9_1_5_1_964 35 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 131 252 (accept_3_4 34 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 131 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 33 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 131 252 (Polychromatic418967fa.accept_13_6_1_5_1_3988 32 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 131 252 (accept_3_4 31 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 131 252 (Polychromatic418967fa.accept_13_4_1_5_1_1628 30 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 131 252
  (Polychromatic418967fa.accept_10_9_1_2_1_522 29 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 131 252 (accept_3_4 28 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 131 252 (Polychromatic418967fa.accept_30_27_11_12_1_15328 27 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 26 131 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 26 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 131 252 (accept_3_4 25 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 131 252 (Polychromatic418967fa.accept_16_8_3_12_1_1819 24 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 131 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 23 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 131 252 (accept_3_4 22 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 131 252 (Polychromatic418967fa.accept_13_8_1_5_1_3176 21 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 131 252 (Polychromatic418967fa.accept_16_4_3_12_1_4892 20 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 131 252 (accept_3_4 19 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 131 252 (Polychromatic418967fa.accept_19_18_17_5_1_4343 18 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 131 252
  (Polychromatic418967fa.accept_13_4_1_5_1_1628 17 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 131 252 (accept_3_4 16 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 131 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 15 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 131 252 (Polychromatic418967fa.accept_15_14_11_12_1_4440 14 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 131 252 (accept_3_4 13 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 131 252 (Polychromatic418967fa.accept_13_12_1_5_1_1650 12 131
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 131 252
  (Polychromatic418967fa.accept_17_11_12_14_1_5431 11 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 131 252 (accept_3_4 10 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 131 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 9 131 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 131 252 (Polychromatic418967fa.accept_13_8_1_5_1_3176 8 131 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 131 252 (accept_3_4 7 131 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 131 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 6
  131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 131 252
  (Polychromatic418967fa.accept_27_5_23_9_1_15327 5 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 131 252 (accept_3_4 4 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  131 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 3 131 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 131 252 (Polychromatic418967fa.accept_19_2_17_5_1_5643 2 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 131 252 (accept_3_4 1 131 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 131
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 123 130 252 (Eq.refl Bool.true) (allA_succ_of_gcd 122 130 252 2 61 65 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 121 130 252
  (Polychromatic418967fa.accept_16_9_2_12_1_1800 121 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 120 130 252 2 60 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 119 130 252 (accept_3_5 119 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 118 130 252 2 59 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 117 130 252 (Polychromatic418967fa.accept_19_3_16_5_1_7098 117 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 116 130 252 2 58 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 130 252
  (Polychromatic418967fa.accept_19_1_16_5_1_5671 115 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 114 130 252 2 57 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 113 130 252 (accept_3_5 113 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 130 252 2 56 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 130 252 (Polychromatic418967fa.accept_11_1_9_10_1_184 111 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 130 252 2 55 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 130 252
  (Polychromatic418967fa.accept_19_14_16_5_1_5668 109 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 108 130 252 2 54 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 107 130 252 (accept_3_5 107 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 130 252 2 53 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 105 130 252 (Polychromatic418967fa.accept_16_9_2_12_1_1800 105 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 130 252 2 52 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 130 252
  (Polychromatic418967fa.accept_15_13_10_12_1_2503 103 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 130 252 2 51 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 130 252 (accept_3_5 101 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 130 252 2 50 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 130 252 (Polychromatic418967fa.accept_15_9_10_12_1_1625 99 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 130 252 2 49 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 130 252
  (Polychromatic418967fa.accept_15_7_10_12_1_2403 97 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 96 130 252 2 48 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 95 130 252 (accept_3_5 95 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 130 252 2 47 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 130 252 (Polychromatic418967fa.accept_17_8_11_14_1_6770 93 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 130 252 2 46 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 130 252
  (Polychromatic418967fa.accept_22_3_20_10_1_12189 91 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 90 130 252 2 45 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 89 130 252 (accept_3_5 89 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 130 252 2 44 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 130 252 (Polychromatic418967fa.accept_16_7_2_12_1_1754 87 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 130 252 2 43 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 130 252
  (Polychromatic418967fa.accept_11_8_9_10_1_503 85 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 130 252 2 42 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 130 252 (accept_3_5 83 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 130 252 2 41 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 130 252 (Polychromatic418967fa.accept_15_6_10_12_1_2538 81 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 130 252 2 40 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 130 252
  (Polychromatic418967fa.accept_16_15_2_12_1_1799 79 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 78 130 252 2 39 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 77 130 252 (accept_3_5 77 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 130 252 2 38 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 130 252 (Polychromatic418967fa.accept_20_15_10_12_1_13874 75 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 130 252 2 37 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 130 252
  (Polychromatic418967fa.accept_15_13_10_12_1_2503 73 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 72 130 252 2 36 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 71 130 252 (accept_3_5 71 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 130 252 2 35 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 130 252 (Polychromatic418967fa.accept_15_9_10_12_1_1625 69 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 130 252 2 34 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 130 252
  (Polychromatic418967fa.accept_11_1_9_10_1_184 67 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 130 252 2 33 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 130 252 (accept_3_5 65 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 130 252 2 32 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 130 252 (Polychromatic418967fa.accept_11_8_9_10_1_503 63 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 130 252 2 31 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 130 252
  (Polychromatic418967fa.accept_22_17_20_10_1_12161 61 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 60 130 252 2 30 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 59 130 252 (accept_3_5 59 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 130 252 2 29 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 130 252 (Polychromatic418967fa.accept_16_9_2_12_1_1800 57 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 130 252 2 28 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 130 252
  (Polychromatic418967fa.accept_16_7_2_12_1_1754 55 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 130 252 2 27 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 130 252 (accept_3_5 53 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 130 252 2 26 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 130 252 (Polychromatic418967fa.accept_15_6_10_12_1_2538 51 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 130 252 2 25 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 130 252
  (Polychromatic418967fa.accept_16_1_2_12_1_1757 49 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 130 252 2 24 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 130 252 (accept_3_5 47 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 130 252 2 23 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 130 252 (Polychromatic418967fa.accept_11_1_9_10_1_184 45 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 130 252 2 22 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 130 252
  (Polychromatic418967fa.accept_15_13_10_12_1_2503 43 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 42 130 252 2 21 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 41 130 252 (accept_3_5 41 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 130 252 2 20 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 130 252 (Polychromatic418967fa.accept_15_9_10_12_1_1625 39 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 130 252 2 19 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 130 252
  (Polychromatic418967fa.accept_15_7_10_12_1_2403 37 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 36 130 252 2 18 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 35 130 252 (accept_3_5 35 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 130 252 2 17 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 130 252 (Polychromatic418967fa.accept_16_1_2_12_1_1757 33 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 130 252 2 16 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 130 252
  (Polychromatic418967fa.accept_16_15_2_12_1_1799 31 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 30 130 252 2 15 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 130 252 (accept_3_5 29 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 130 252 2 14 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 27 130 252 (Polychromatic418967fa.accept_19_8_16_5_1_8583 27 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 130 252 2 13 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 130 252
  (Polychromatic418967fa.accept_16_9_2_12_1_1800 25 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 130 252 2 12 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 130 252 (accept_3_5 23 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 130 252 2 11 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 130 252 (Polychromatic418967fa.accept_15_6_10_12_1_2538 21 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 130 252 2 10 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 130 252
  (Polychromatic418967fa.accept_11_8_9_10_1_503 19 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 130 252 2 9 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 130 252 (accept_3_5 17 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 130 252 2 8 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 15 130 252 (Polychromatic418967fa.accept_16_15_2_12_1_1799 15 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 130 252 2 7 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 130 252
  (Polychromatic418967fa.accept_15_13_10_12_1_2503 13 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 130 252 2 6 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 130 252 (accept_3_5 11 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 130 252 2 5 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 130 252 (Polychromatic418967fa.accept_15_9_10_12_1_1625 9 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 130 252 2 4 65 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 130 252
  (Polychromatic418967fa.accept_15_7_10_12_1_2403 7 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 130 252 2 3 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 130 252 (accept_3_5 5 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 130
  252 2 2 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3
  130 252 (Polychromatic418967fa.accept_17_3_11_14_1_2071 3 130 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 2 130 252 2 1 65 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 1 130 252 (Polychromatic418967fa.accept_11_1_9_10_1_184 1 130 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 130
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 124 129 252 (Eq.refl Bool.true) (allA_succ_of_gcd 123 129 252 3 41 43 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 122 129 252
  (Polychromatic418967fa.accept_20_2_9_12_1_2546 122 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 121 129 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 121 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 120 129 252 3 40 43 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 119 129 252
  (Polychromatic418967fa.accept_11_9_8_10_1_934 119 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 129 252 (Polychromatic418967fa.accept_13_1_12_5_1_1601 118 129 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 117 129 252 3 39 43 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 116 129 252
  (Polychromatic418967fa.accept_16_4_1_12_1_1792 116 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 115 129 252 (Polychromatic418967fa.accept_15_10_9_12_1_2497 115 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 114 129 252 3 38 43 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 129 252
  (Polychromatic418967fa.accept_23_21_14_22_1_13707 113 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 112 129 252 (Polychromatic418967fa.accept_13_8_12_5_1_1604 112 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 111 129 252 3 37 43 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 110 129 252
  (Polychromatic418967fa.accept_13_6_12_5_1_2304 110 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 129 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 109 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 129 252 3 36 43 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 129 252
  (Polychromatic418967fa.accept_10_7_9_2_1_1887 107 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 129 252 (Polychromatic418967fa.accept_13_2_12_5_1_1602 106 129 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 105 129 252 3 35 43 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 104 129 252
  (Polychromatic418967fa.accept_15_14_9_12_1_2498 104 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 129 252 (Polychromatic418967fa.accept_17_1_10_14_1_1173 103 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 129 252 3 34 43 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 129 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 101 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 129 252 (Polychromatic418967fa.accept_15_10_9_12_1_2497 100 129 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 99 129 252 3 33 43 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 129 252
  (Polychromatic418967fa.accept_13_7_12_5_1_1603 98 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 129 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887 97 129 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 129 252 3 32 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 129 252 (Polychromatic418967fa.accept_13_4_12_5_1_476
  95 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 129 252
  (Polychromatic418967fa.accept_15_4_9_12_1_2495 94 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 93 129 252 3 31 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 92 129 252 (Polychromatic418967fa.accept_13_1_12_5_1_1601 92 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 129 252
  (Polychromatic418967fa.accept_10_1_9_2_1_45 91 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 129 252 3 30 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 129 252 (Polychromatic418967fa.accept_15_14_9_12_1_2498 89 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 129 252
  (Polychromatic418967fa.accept_16_8_1_12_1_984 88 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 129 252 3 29 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 129 252 (Polychromatic418967fa.accept_11_9_8_10_1_934 86 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 129 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 85 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 129 252 3 28 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 129 252 (Polychromatic418967fa.accept_20_3_9_12_1_6671 83 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 129 252
  (Polychromatic418967fa.accept_13_4_12_5_1_476 82 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 129 252 3 27 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 129 252 (Polychromatic418967fa.accept_13_2_12_5_1_1602 80 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 129 252
  (Polychromatic418967fa.accept_13_1_12_5_1_1601 79 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 129 252 3 26 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 129 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 77 129 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 129 252
  (Polychromatic418967fa.accept_27_22_21_9_1_15326 76 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 75 129 252 3 25 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 74 129 252 (Polychromatic418967fa.accept_15_14_9_12_1_2498 74 129 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 129 252
  (Polychromatic418967fa.accept_13_8_12_5_1_1604 73 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 129 252 3 24 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 129 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 71 129 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 129 252
  (Polychromatic418967fa.accept_15_10_9_12_1_2497 70 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 69 129 252 3 23 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 68 129 252 (Polychromatic418967fa.accept_16_4_1_12_1_1792 68 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 129 252
  (Polychromatic418967fa.accept_10_7_9_2_1_1887 67 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 129 252 3 22 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 129 252 (Polychromatic418967fa.accept_15_5_9_12_1_1599 65 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 129 252
  (Polychromatic418967fa.accept_11_9_8_10_1_934 64 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 129 252 3 21 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 129 252 (Polychromatic418967fa.accept_20_2_9_12_1_2546 62 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 129 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 61 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 129 252 3 20 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 129 252 (Polychromatic418967fa.accept_13_7_12_5_1_1603 59 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 129 252
  (Polychromatic418967fa.accept_13_6_12_5_1_2304 58 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 129 252 3 19 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 129 252 (Polychromatic418967fa.accept_13_4_12_5_1_476 56 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 129 252
  (Polychromatic418967fa.accept_15_10_9_12_1_2497 55 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 54 129 252 3 18 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 53 129 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 53 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 129 252
  (Polychromatic418967fa.accept_16_4_1_12_1_1792 52 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 129 252 3 17 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 129 252 (Polychromatic418967fa.accept_15_5_9_12_1_1599 50 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 129 252
  (Polychromatic418967fa.accept_15_4_9_12_1_2495 49 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 129 252 3 16 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 129 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887 47 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 129 252
  (Polychromatic418967fa.accept_13_7_12_5_1_1603 46 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 129 252 3 15 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 129 252 (Polychromatic418967fa.accept_15_14_9_12_1_2498 44 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 129 252
  (Polychromatic418967fa.accept_13_4_12_5_1_476 43 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 129 252 3 14 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 129 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 41 129 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 129 252
  (Polychromatic418967fa.accept_13_1_12_5_1_1601 40 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 129 252 3 13 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 129 252 (Polychromatic418967fa.accept_23_15_14_22_1_3713 38 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 129 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 37 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 129 252 3 12 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 129 252 (Polychromatic418967fa.accept_15_5_9_12_1_1599 35 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 129 252
  (Polychromatic418967fa.accept_13_8_12_5_1_1604 34 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 129 252 3 11 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 129 252 (Polychromatic418967fa.accept_13_6_12_5_1_2304 32 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 129 252
  (Polychromatic418967fa.accept_10_1_9_2_1_45 31 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 129 252 3 10 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 129 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 29 129 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 129 252
  (Polychromatic418967fa.accept_13_2_12_5_1_1602 28 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 129 252 3 9 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 129 252 (Polychromatic418967fa.accept_27_26_21_9_1_15325 26 129 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 129 252
  (Polychromatic418967fa.accept_15_10_9_12_1_2497 25 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 24 129 252 3 8 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 23 129 252 (Polychromatic418967fa.accept_19_4_15_5_1_3043 23 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 129 252
  (Polychromatic418967fa.accept_17_5_10_14_1_2083 22 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 21 129 252 3 7 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 20 129 252 (Polychromatic418967fa.accept_11_9_8_10_1_934 20 129 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 129 252
  (Polychromatic418967fa.accept_13_6_12_5_1_2304 19 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 129 252 3 6 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 129 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887 17 129 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 129 252 (Polychromatic418967fa.accept_27_16_21_9_1_15324 16
  129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 129 252 3 5 43 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 129 252
  (Polychromatic418967fa.accept_13_1_12_5_1_1601 14 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 129 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 13 129 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 129 252 3 4 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 129 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 11
  129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 129 252
  (Polychromatic418967fa.accept_15_10_9_12_1_2497 10 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 9 129 252 3 3 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 8 129 252 (Polychromatic418967fa.accept_13_8_12_5_1_1604 8 129 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 129 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887
  7 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 129 252 3 2 43 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 129 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 5 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 129 252 (Polychromatic418967fa.accept_13_4_12_5_1_476 4 129 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 129 252 3 1 43 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 129 252 (Polychromatic418967fa.accept_13_2_12_5_1_1602 2 129 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 129 252
  (Polychromatic418967fa.accept_10_1_9_2_1_45 1 129 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 129
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 125 128 252 (Eq.refl Bool.true) (allA_succ_of_gcd 124 128 252 4 31 32 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 123 128 252
  (Polychromatic418967fa.accept_13_6_11_5_1_133 123 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 122 128 252 2 61 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 121 128 252 (accept_3_4 121 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 120 128 252 4 30 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 119 128 252 (Polychromatic418967fa.accept_22_9_18_10_1_7319 119 128 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 118 128 252 2 59 64 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 117 128 252
  (Polychromatic418967fa.accept_19_3_14_5_1_8597 117 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 116 128 252 4 29 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 115 128 252 (accept_3_4 115 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 128 252 2 57 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 128 252 (Polychromatic418967fa.accept_11_3_7_10_1_180 113 128 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 128 252 4 28 32 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 111 128 252
  (Polychromatic418967fa.accept_13_7_11_5_1_2302 111 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 110 128 252 2 55 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 109 128 252 (accept_3_4 109 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 128 252 4 27 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 128 252 (Polychromatic418967fa.accept_13_3_11_5_1_2348 107 128 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 128 252 2 53 64 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 128 252
  (Polychromatic418967fa.accept_10_5_8_2_1_517 105 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 128 252 4 26 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 128 252 (accept_3_4 103 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 128 252 2 51 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 128 252 (Polychromatic418967fa.accept_15_11_8_12_1_4437 101 128 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 128 252 4 25 32 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 128 252
  (Polychromatic418967fa.accept_22_11_18_10_1_12179 99 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 98 128 252 2 49 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 97 128 252 (accept_3_4 97 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 128 252 4 24 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 128 252 (Polychromatic418967fa.accept_10_5_8_2_1_517 95 128 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 128 252 2 47 64 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 128 252
  (Polychromatic418967fa.accept_15_3_8_12_1_900 93 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 128 252 4 23 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 128 252 (accept_3_4 91 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 128 252 2 45 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 128 252 (Polychromatic418967fa.accept_17_4_9_14_1_5406 89 128 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 128 252 4 22 32 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 128 252
  (Polychromatic418967fa.accept_19_11_14_5_1_5629 87 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 86 128 252 2 43 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 85 128 252 (accept_3_4 85 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 128 252 4 21 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 128 252 (Polychromatic418967fa.accept_22_17_18_10_1_5783 83 128 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 128 252 2 41 64 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 128 252
  (Polychromatic418967fa.accept_13_3_11_5_1_2348 81 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 128 252 4 20 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 128 252 (accept_3_4 79 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 128 252 2 39 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 128 252 (Polychromatic418967fa.accept_22_11_18_10_1_12179 77 128 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 128 252 4 19 32 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 128 252
  (Polychromatic418967fa.accept_10_5_8_2_1_517 75 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 128 252 2 37 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 128 252 (accept_3_4 73 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 128 252 4 18 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 128 252 (Polychromatic418967fa.accept_13_6_11_5_1_133 71 128 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 128 252 2 35 64 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 128 252
  (Polychromatic418967fa.accept_11_3_7_10_1_180 69 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 128 252 4 17 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 128 252 (accept_3_4 67 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 128 252 2 33 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 128 252 (Polychromatic418967fa.accept_10_5_8_2_1_517 65 128 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 128 252 4 16 32 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 128 252
  (Polychromatic418967fa.accept_15_3_8_12_1_900 63 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 128 252 2 31 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 128 252 (accept_3_4 61 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 128 252 4 15 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 128 252 (Polychromatic418967fa.accept_13_7_11_5_1_2302 59 128 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 128 252 2 29 64 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 128 252
  (Polychromatic418967fa.accept_26_5_24_18_1_15323 57 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 56 128 252 4 14 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 55 128 252 (accept_3_4 55 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 128 252 2 27 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 128 252 (Polychromatic418967fa.accept_22_9_18_10_1_7319 53 128 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 128 252 4 13 32 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 128 252
  (Polychromatic418967fa.accept_19_13_14_5_1_8545 51 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 50 128 252 2 25 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 49 128 252 (accept_3_4 49 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 128 252 4 12 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 128 252 (Polychromatic418967fa.accept_11_3_7_10_1_180 47 128 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 128 252 2 23 64 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 128 252
  (Polychromatic418967fa.accept_10_5_8_2_1_517 45 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 128 252 4 11 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 128 252 (accept_3_4 43 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 128 252 2 21 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 128 252 (Polychromatic418967fa.accept_15_11_8_12_1_4437 41 128 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 128 252 4 10 32 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 128 252
  (Polychromatic418967fa.accept_17_5_9_14_1_4282 39 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 128 252 2 19 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 128 252 (accept_3_4 37 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 128 252 4 9 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 128 252 (Polychromatic418967fa.accept_10_5_8_2_1_517 35 128 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 128 252 2 17 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 128 252 (Polychromatic418967fa.accept_13_7_11_5_1_2302
  33 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 128 252 4 8 32 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 128 252
  (accept_3_4 31 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 128 252 2 15 64 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 128 252
  (Polychromatic418967fa.accept_13_3_11_5_1_2348 29 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 128 252 4 7 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 128 252 (Polychromatic418967fa.accept_19_8_14_5_1_9919 27 128 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 128 252 2 13 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 128 252 (accept_3_4 25 128 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 24 128 252 4 6 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 128 252 (Polychromatic418967fa.accept_24_23_8_12_1_13591 23 128
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 128 252 2 11 64 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 128 252
  (Polychromatic418967fa.accept_17_4_9_14_1_5406 21 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 128 252 4 5 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 128 252 (accept_3_4 19 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18
  128 252 2 9 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 128 252 (Polychromatic418967fa.accept_19_17_14_5_1_8561 17 128 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 128 252 4 4 32 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 128 252
  (Polychromatic418967fa.accept_10_5_8_2_1_517 15 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 128 252 2 7 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 128 252 (accept_3_4 13 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 128 252 4 3 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 128 252 (Polychromatic418967fa.accept_15_11_8_12_1_4437 11 128 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 128 252 2 5 64 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 128 252
  (Polychromatic418967fa.accept_19_9_14_5_1_1890 9 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 128 252 4 2 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 128 252 (accept_3_4 7 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 128
  252 2 3 64 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  128 252 (Polychromatic418967fa.accept_10_5_8_2_1_517 5 128 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 128 252 4 1 32 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 3 128 252 (Polychromatic418967fa.accept_11_3_7_10_1_180 3 128 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 128 252 2 1 64 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 128 252 (accept_3_4 1 128 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 128
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 126 127 252 (Eq.refl Bool.true) (allA_succ_of_accept 125 127 252 (accept_3_5 125 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 127 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 124 127
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 123 127 252
  (Polychromatic418967fa.accept_8_3_7_4_1_42 123 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 122 127 252 (accept_3_5 122 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  121 127 252 (Polychromatic418967fa.accept_13_4_10_5_1_1644 121 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 120 127 252 (Polychromatic418967fa.accept_16_8_15_12_1_1747 120 127 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 127 252 (accept_3_5 119 127 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 127 252
  (Polychromatic418967fa.accept_17_16_8_14_1_6757 118 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 117 127 252 (Polychromatic418967fa.accept_20_17_7_12_1_6632 117 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 127 252 (accept_3_5 116 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 127 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 115 127
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 127 252
  (Polychromatic418967fa.accept_10_4_7_2_1_211 114 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 127 252 (accept_3_5 113 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  112 127 252 (Polychromatic418967fa.accept_13_8_10_5_1_977 112 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 127 252 (Polychromatic418967fa.accept_15_6_7_12_1_869 111 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 127 252 (accept_3_5 110 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 127 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 109 127
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 127 252
  (Polychromatic418967fa.accept_13_4_10_5_1_1644 108 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 127 252 (accept_3_5 107 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 127 252 (Polychromatic418967fa.accept_13_2_10_5_1_1643 106 127 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 127 252 (Polychromatic418967fa.accept_10_5_7_2_1_516
  105 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 127 252 (accept_3_5
  104 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 127 252
  (Polychromatic418967fa.accept_19_8_13_5_1_1889 103 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 127 252 (Polychromatic418967fa.accept_19_7_13_5_1_7125 102 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 127 252 (accept_3_5 101 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 127 252 (Polychromatic418967fa.accept_15_10_7_12_1_2490 100
  127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 127 252
  (Polychromatic418967fa.accept_8_3_7_4_1_42 99 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 127 252 (accept_3_5 98 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 127 252 (Polychromatic418967fa.accept_13_6_10_5_1_1648 97 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 127 252 (Polychromatic418967fa.accept_15_6_7_12_1_869 96 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 127 252 (accept_3_5 95 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 127 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 94 127
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 127 252
  (Polychromatic418967fa.accept_11_5_6_10_1_1432 93 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 127 252 (accept_3_5 92 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 127 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 91 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 127 252 (Polychromatic418967fa.accept_19_14_13_5_1_9905 90 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 127 252 (accept_3_5 89 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 127 252 (Polychromatic418967fa.accept_16_8_15_12_1_1747 88 127
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 127 252
  (Polychromatic418967fa.accept_19_11_13_5_1_5714 87 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 127 252 (accept_3_5 86 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 127 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 85 127 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 127 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 84 127
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 127 252 (accept_3_5 83 127
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 127 252
  (Polychromatic418967fa.accept_11_5_6_10_1_1432 82 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 81 127 252 (Polychromatic418967fa.accept_15_6_7_12_1_869 81 127 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 127 252 (accept_3_5 80 127 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 127 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 79 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 127 252
  (Polychromatic418967fa.accept_15_3_7_12_1_372 78 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 127 252 (accept_3_5 77 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 127 252 (Polychromatic418967fa.accept_24_4_7_12_1_15322 76 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 127 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 75 127 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 127 252 (accept_3_5 74 127 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 127 252 (Polychromatic418967fa.accept_13_8_10_5_1_977 73 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 127 252
  (Polychromatic418967fa.accept_16_8_15_12_1_1747 72 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 127 252 (accept_3_5 71 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 127 252 (Polychromatic418967fa.accept_15_10_7_12_1_2490 70 127 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 127 252 (Polychromatic418967fa.accept_10_9_7_2_1_887
  69 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 127 252 (accept_3_5 68
  127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 127 252
  (Polychromatic418967fa.accept_8_3_7_4_1_42 67 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 127 252 (Polychromatic418967fa.accept_15_6_7_12_1_869 66 127 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 127 252 (accept_3_5 65 127 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 127 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 64 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 127 252
  (Polychromatic418967fa.accept_15_3_7_12_1_372 63 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 127 252 (accept_3_5 62 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 127 252 (Polychromatic418967fa.accept_16_13_15_12_1_1748 61 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 127 252 (Polychromatic418967fa.accept_11_5_6_10_1_1432 60 127 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 127 252 (accept_3_5 59 127 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 127 252
  (Polychromatic418967fa.accept_13_6_10_5_1_1648 58 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 127 252 (Polychromatic418967fa.accept_17_6_8_14_1_6706 57 127 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 127 252 (accept_3_5 56 127 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 127 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 55 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 127 252
  (Polychromatic418967fa.accept_10_4_7_2_1_211 54 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 127 252 (accept_3_5 53 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 127 252 (Polychromatic418967fa.accept_16_4_15_12_1_1745 52 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 127 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 51 127 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 127 252 (accept_3_5 50 127 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 127 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 49 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 127 252
  (Polychromatic418967fa.accept_15_3_7_12_1_372 48 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 127 252 (accept_3_5 47 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 127 252 (Polychromatic418967fa.accept_19_8_13_5_1_1889 46 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 127 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 45 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 127 252 (accept_3_5 44 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 127 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 43 127 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 127 252
  (Polychromatic418967fa.accept_20_2_7_12_1_5215 42 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 127 252 (accept_3_5 41 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 127 252 (Polychromatic418967fa.accept_15_10_7_12_1_2490 40 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 127 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 39 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 127 252 (accept_3_5 38 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 127 252 (Polychromatic418967fa.accept_19_18_13_5_1_8608 37 127
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 127 252
  (Polychromatic418967fa.accept_15_6_7_12_1_869 36 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 127 252 (accept_3_5 35 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 127 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 34 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 127 252 (Polychromatic418967fa.accept_15_3_7_12_1_372 33 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 127 252 (accept_3_5 32 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 127 252 (Polychromatic418967fa.accept_19_12_13_5_1_11331 31
  127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 127 252
  (Polychromatic418967fa.accept_13_4_10_5_1_1644 30 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 127 252 (accept_3_5 29 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 127 252 (Polychromatic418967fa.accept_13_2_10_5_1_1643 28 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 127 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 27 127 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 127 252 (accept_3_5 26 127 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 127 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 25 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 127 252
  (Polychromatic418967fa.accept_10_4_7_2_1_211 24 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 127 252 (accept_3_5 23 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 127 252 (Polychromatic418967fa.accept_20_2_7_12_1_5215 22 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 127 252 (Polychromatic418967fa.accept_13_8_10_5_1_977 21 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 127 252 (accept_3_5 20 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 127 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 19 127 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 127 252
  (Polychromatic418967fa.accept_15_3_7_12_1_372 18 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 127 252 (accept_3_5 17 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 127 252 (Polychromatic418967fa.accept_11_5_6_10_1_1432 16 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 127 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 15 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 127 252 (accept_3_5 14 127 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 127 252 (Polychromatic418967fa.accept_16_13_15_12_1_1748 13
  127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 127 252
  (Polychromatic418967fa.accept_19_12_13_5_1_11331 12 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 127 252 (accept_3_5 11 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 127 252 (Polychromatic418967fa.accept_15_10_7_12_1_2490 10 127 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 127 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 9
  127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 127 252 (accept_3_5 8 127
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 127 252
  (Polychromatic418967fa.accept_17_7_8_14_1_6720 7 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 127 252 (Polychromatic418967fa.accept_13_6_10_5_1_1648 6 127 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 127 252 (accept_3_5 5 127 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 127 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 4 127 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 127 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 3
  127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 127 252 (accept_3_5 2 127
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 127 252
  (Polychromatic418967fa.accept_27_1_19_9_1_3593 1 127 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 127
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 126 252 (allA_succ_of_accept 125 126 252 (Polychromatic418967fa.accept_11_4_5_10_1_926 125 126 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 124 126 252 2 62 63 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 123 126 252 3 41 42 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 122 126 252 2 61 63 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 121 126 252
  (Polychromatic418967fa.accept_10_1_6_2_1_867 121 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 120 126 252 6 20 21 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 119 126 252 7 17 18 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 118 126 252 2 59 63 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 117 126 252 9 13 14 28 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 116 126 252 2 58 63 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 126 252
  (Polychromatic418967fa.accept_15_10_6_12_1_1645 115 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 114 126 252 6 19 21 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 113 126 252 (Polychromatic418967fa.accept_22_3_16_10_1_7310 113 126 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 126 252 14 8 9 18 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 111 126 252 3 37 42 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 110 126 252 2 55 63
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 126 252
  (Polychromatic418967fa.accept_24_13_6_12_1_10353 109 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 108 126 252 18 6 7 14 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 107 126 252 (Polychromatic418967fa.accept_13_3_9_5_1_2340 107 126 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 126 252 2 53 63 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 105 126 252 21 5 6 12
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 104 126 252 2 52 63
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 126 252
  (Polychromatic418967fa.accept_11_4_5_10_1_926 103 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 126 252 6 17 21 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 126 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 101 126 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 126 252 2 50 63 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 99 126 252 9 11 14 28 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 98 126 252 14 7 9 18 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 126 252
  (Polychromatic418967fa.accept_15_7_6_12_1_1614 97 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 126 252 6 16 21 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 126 252 (Polychromatic418967fa.accept_13_4_9_5_1_1641 95 126 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 126 252 2 47 63 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 93 126 252 3 31 42 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 92 126 252 2 46 63 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 91 126 252 7 13 18
  36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 90 126 252 18 5 7
  14 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 126 252
  (Polychromatic418967fa.accept_17_4_7_14_1_10583 89 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 88 126 252 2 44 63 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 87 126 252 3 29 42 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 126 252 2 43 63 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 126 252
  (Polychromatic418967fa.accept_15_10_6_12_1_1645 85 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 84 126 252 42 2 3 6 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 126 252 (Polychromatic418967fa.accept_11_6_5_10_1_2724 83 126 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 126 252 2 41 63 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 126 252 9 9 14 28 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 126 252 2 40 63 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 126 252
  (Polychromatic418967fa.accept_13_1_9_5_1_1598 79 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 126 252 6 13 21 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 77 126 252 7 11 18 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 76 126 252 2 38 63 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 126 252 3 25 42 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 126 252 2 37 63 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 126 252
  (Polychromatic418967fa.accept_19_16_12_5_1_8578 73 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 72 126 252 18 4 7 14 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 71 126 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 71 126 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 126 252 14 5 9 18 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 126 252 3 23 42 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 126 252 2 34 63 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 126 252
  (Polychromatic418967fa.accept_13_2_9_5_1_959 67 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 126 252 6 11 21 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 126 252 (Polychromatic418967fa.accept_15_5_6_12_1_916 65 126 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 126 252 2 32 63 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 126 252 63 1 2 4 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 126 252 2 31 63 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 126 252
  (Polychromatic418967fa.accept_10_1_6_2_1_867 61 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 126 252 6 10 21 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 126 252 (Polychromatic418967fa.accept_11_4_5_10_1_926 59 126 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 126 252 2 29 63 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 126 252 3 19 42 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 126 252 14 4 9 18 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 126 252
  (Polychromatic418967fa.accept_13_3_9_5_1_2340 55 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 126 252 18 3 7 14 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 126 252 (Polychromatic418967fa.accept_13_1_9_5_1_1598 53 126 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 126 252 2 26 63 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 126 252 3 17 42 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 126 252 2 25 63 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 49 126 252 7 7 18 36 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 48 126 252 6 8 21 42 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 126 252
  (Polychromatic418967fa.accept_15_2_6_12_1_1613 47 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 126 252 2 23 63 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 45 126 252 9 5 14 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 44 126 252 2 22 63 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 43 126 252 (Polychromatic418967fa.accept_13_4_9_5_1_1641 43 126 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 126 252 42 1 3 6 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 126 252
  (Polychromatic418967fa.accept_10_1_6_2_1_867 41 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 126 252 2 20 63 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 39 126 252 3 13 42 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 38 126 252 2 19 63 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 126 252 (Polychromatic418967fa.accept_11_4_5_10_1_926 37 126
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 126 252 18 2 7 14 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 35 126 252 7 5 18 36 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 34 126 252 2 17 63 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 126 252 3 11 42
  84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 126 252 2 16
  63 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 126 252
  (Polychromatic418967fa.accept_10_1_6_2_1_867 31 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 126 252 6 5 21 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 126 252 (Polychromatic418967fa.accept_13_3_9_5_1_2340 29 126 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 126 252 14 2 9 18 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 126 252 9 3 14 28 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 126 252 2 13 63 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 126 252
  (Polychromatic418967fa.accept_15_10_6_12_1_1645 25 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 24 126 252 6 4 21 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 23 126 252 (Polychromatic418967fa.accept_17_6_7_14_1_6704 23 126 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 126 252 2 11 63 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 126 252 21 1 6 12 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 126 252 2 10 63 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 126 252
  (Polychromatic418967fa.accept_23_19_11_22_1_15190 19 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 18 126 252 18 1 7 14 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 17 126 252 (Polychromatic418967fa.accept_11_6_5_10_1_2724 17 126 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 126 252 2 8 63 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 126 252 3 5 42 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 126 252 14 1 9 18 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 126 252
  (Polychromatic418967fa.accept_19_13_12_5_1_9943 13 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 126 252 6 2 21 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 126 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 11 126 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 126 252 2 5 63 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 126 252 9 1 14 28 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 126 252 2 4 63 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 7 126 252 7 1 18 36 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 6 126 252 6 1 21 42 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 126 252
  (Polychromatic418967fa.accept_15_5_6_12_1_916 5 126 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 4 126 252 2 2 63 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 3 126 252 3 1 42 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 2 126 252 2 1 63 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 126 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 1 126 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 126
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 125 252 (allA_succ_of_accept 124 125 252 (accept_3_4 124 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 123 125 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 123 125 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 125 252 (Polychromatic418967fa.accept_15_2_5_12_1_369 122 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 125 252 (accept_3_4 121 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 125 252
  (Polychromatic418967fa.accept_13_3_8_5_1_974 120 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 119 125 252 (Polychromatic418967fa.accept_26_15_21_18_1_15321 119 125 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 125 252 (accept_3_4 118 125 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 117 125 252 (Polychromatic418967fa.accept_10_7_5_2_1_880 117 125 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 125 252
  (Polychromatic418967fa.accept_13_12_8_5_1_976 116 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 125 252 (accept_3_4 115 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 125 252 (Polychromatic418967fa.accept_13_10_8_5_1_1616 114 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 113 125 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 113 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 125 252 (accept_3_4 112 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 125 252 (Polychromatic418967fa.accept_15_6_5_12_1_1642 111
  125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 125 252
  (Polychromatic418967fa.accept_17_8_6_14_1_6718 110 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 125 252 (accept_3_4 109 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 108 125 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 108 125 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 125 252 (Polychromatic418967fa.accept_10_7_5_2_1_880 107 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 125 252 (accept_3_4 106 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 125 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 105 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 125 252 (Polychromatic418967fa.accept_11_5_4_10_1_524 104 125 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 125 252 (accept_3_4 103 125 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 102 125 252 (Polychromatic418967fa.accept_22_14_15_10_1_12213 102 125 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 125 252
  (Polychromatic418967fa.accept_13_10_8_5_1_1616 101 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 125 252 (accept_3_4 100 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 125 252 (Polychromatic418967fa.accept_15_9_5_12_1_1640 99 125 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 125 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 98 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 125 252 (accept_3_4 97 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 125 252
  (Polychromatic418967fa.accept_15_6_5_12_1_1642 96 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 125 252 (Polychromatic418967fa.accept_16_15_13_12_1_1787 95 125 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 125 252 (accept_3_4 94 125 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 125 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 93 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 125 252
  (Polychromatic418967fa.accept_13_1_8_5_1_2315 92 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 125 252 (accept_3_4 91 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 125 252 (Polychromatic418967fa.accept_13_12_8_5_1_976 90 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 125 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 89 125 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 125 252 (accept_3_4 88 125 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 125 252 (Polychromatic418967fa.accept_10_7_5_2_1_880 87 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 125 252
  (Polychromatic418967fa.accept_19_10_11_5_1_7093 86 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 85 125 252 (accept_3_4 85 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 125 252 (Polychromatic418967fa.accept_15_9_5_12_1_1640 84 125 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 125 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 83 125 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 125 252 (accept_3_4 82 125 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 125 252 (Polychromatic418967fa.accept_8_1_5_4_1_388
  81 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 125 252
  (Polychromatic418967fa.accept_22_14_15_10_1_12213 80 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 125 252 (accept_3_4 79 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 125 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 78 125 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 125 252 (Polychromatic418967fa.accept_10_7_5_2_1_880 77 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 125 252 (accept_3_4 76 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 125 252
  (Polychromatic418967fa.accept_13_10_8_5_1_1616 75 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 125 252 (Polychromatic418967fa.accept_16_10_13_12_1_4873 74 125 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 125 252 (accept_3_4 73 125 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 125 252 (Polychromatic418967fa.accept_16_8_13_12_1_3809 72 125 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 125 252
  (Polychromatic418967fa.accept_11_5_4_10_1_524 71 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 125 252 (accept_3_4 70 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 125 252 (Polychromatic418967fa.accept_15_9_5_12_1_1640 69 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 125 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 68 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 125 252 (accept_3_4 67 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 125 252 (Polychromatic418967fa.accept_13_1_8_5_1_2315 66 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 125 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 65 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 125 252 (accept_3_4 64 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 125 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 63 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 125 252 (Polychromatic418967fa.accept_13_10_8_5_1_1616 62 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 125 252 (accept_3_4 61 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 125 252 (Polychromatic418967fa.accept_11_5_4_10_1_524 60 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 125 252
  (Polychromatic418967fa.accept_17_8_6_14_1_6718 59 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 125 252 (accept_3_4 58 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 125 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 57 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 125 252 (Polychromatic418967fa.accept_16_8_13_12_1_3809 56 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 125 252 (accept_3_4 55 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 125 252 (Polychromatic418967fa.accept_15_9_5_12_1_1640 54 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 125 252
  (Polychromatic418967fa.accept_10_3_5_2_1_38 53 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 125 252 (accept_3_4 52 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 125 252 (Polychromatic418967fa.accept_13_12_8_5_1_976 51 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 125 252 (Polychromatic418967fa.accept_19_12_11_5_1_950 50 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 125 252 (accept_3_4 49 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 125 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 48 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 125 252
  (Polychromatic418967fa.accept_10_7_5_2_1_880 47 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 125 252 (accept_3_4 46 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 125 252 (Polychromatic418967fa.accept_27_18_17_9_1_15320 45 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 44 125 252 (Polychromatic418967fa.accept_19_6_11_5_1_5628 44 125 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 125 252 (accept_3_4 43 125 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 125 252 (Polychromatic418967fa.accept_13_3_8_5_1_974
  42 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 125 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 41 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 125 252 (accept_3_4 40 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 125 252 (Polychromatic418967fa.accept_15_9_5_12_1_1640 39 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 125 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 38 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 125 252 (accept_3_4 37 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 125 252 (Polychromatic418967fa.accept_13_10_8_5_1_1616 36 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 125 252
  (Polychromatic418967fa.accept_19_16_11_5_1_11315 35 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 125 252 (accept_3_4 34 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 125 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 33 125 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 125 252 (Polychromatic418967fa.accept_15_2_5_12_1_369 32 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 125 252 (accept_3_4 31 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 125 252
  (Polychromatic418967fa.accept_20_10_5_12_1_13866 30 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 125 252 (Polychromatic418967fa.accept_13_3_8_5_1_974 29 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 125 252 (accept_3_4 28 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 125 252 (Polychromatic418967fa.accept_10_7_5_2_1_880 27 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 125 252
  (Polychromatic418967fa.accept_16_10_13_12_1_4873 26 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 125 252 (accept_3_4 25 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 125 252 (Polychromatic418967fa.accept_15_9_5_12_1_1640 24 125 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 125 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 23 125 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 125 252 (accept_3_4 22 125 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 125 252
  (Polychromatic418967fa.accept_15_6_5_12_1_1642 21 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 125 252 (Polychromatic418967fa.accept_16_4_13_12_1_1740 20 125 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 125 252 (accept_3_4 19 125 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 125 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 18 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 125 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 17 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 125 252 (accept_3_4 16 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 125 252 (Polychromatic418967fa.accept_16_15_13_12_1_1787 15 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 14 125 252 (Polychromatic418967fa.accept_13_1_8_5_1_2315 14 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 125 252 (accept_3_4 13 125 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 125 252 (Polychromatic418967fa.accept_13_12_8_5_1_976 12 125
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 125 252
  (Polychromatic418967fa.accept_22_11_15_10_1_9098 11 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 125 252 (accept_3_4 10 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 125 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 9 125 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 125 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 8 125 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 125 252 (accept_3_4 7 125 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 125 252 (Polychromatic418967fa.accept_15_6_5_12_1_1642
  6 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 125 252
  (Polychromatic418967fa.accept_11_5_4_10_1_524 5 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 125 252 (accept_3_4 4 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  125 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 3 125 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 125 252 (Polychromatic418967fa.accept_15_2_5_12_1_369 2 125 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 125 252 (accept_3_4 1 125 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 125
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 124 252 (allA_succ_of_accept 123 124 252 (Polychromatic418967fa.accept_23_8_9_22_1_15319 123 124 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 122 124 252 2 61 62 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 121 124 252
  (Polychromatic418967fa.accept_15_1_4_12_1_2401 121 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 120 124 252 4 30 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 119 124 252 (accept_3_5 119 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 118 124 252 2 59 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 117 124 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 117 124 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 116 124 252 4 29 31 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 124 252
  (Polychromatic418967fa.accept_13_11_7_5_1_2314 115 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 114 124 252 2 57 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 113 124 252 (accept_3_5 113 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 124 252 4 28 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 124 252 (Polychromatic418967fa.accept_17_9_5_14_1_4277 111 124 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 124 252 2 55 62 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 124 252
  (Polychromatic418967fa.accept_19_14_10_5_1_3073 109 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 108 124 252 4 27 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 107 124 252 (accept_3_5 107 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 124 252 2 53 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 105 124 252 (Polychromatic418967fa.accept_23_13_9_22_1_8764 105 124 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 124 252 4 26 31 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 124 252
  (Polychromatic418967fa.accept_13_12_7_5_1_3147 103 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 124 252 2 51 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 124 252 (accept_3_5 101 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 124 252 4 25 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 124 252 (Polychromatic418967fa.accept_15_9_4_12_1_1611 99 124 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 124 252 2 49 62 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 124 252
  (Polychromatic418967fa.accept_10_7_4_2_1_903 97 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 124 252 4 24 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 124 252 (accept_3_5 95 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 124 252 2 47 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 124 252 (Polychromatic418967fa.accept_13_2_7_5_1_3189 93 124 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 124 252 4 23 31 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 124 252
  (Polychromatic418967fa.accept_15_1_4_12_1_2401 91 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 124 252 2 45 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 124 252 (accept_3_5 89 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 124 252 4 22 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 124 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 87 124 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 124 252 2 43 62 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 124 252
  (Polychromatic418967fa.accept_24_13_4_12_1_15239 85 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 84 124 252 4 21 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 83 124 252 (accept_3_5 83 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 124 252 2 41 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 124 252 (Polychromatic418967fa.accept_22_15_14_10_1_12219 81 124 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 124 252 4 20 31 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 124 252
  (Polychromatic418967fa.accept_19_3_10_5_1_4314 79 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 124 252 2 39 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 124 252 (accept_3_5 77 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 124 252 4 19 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 124 252 (Polychromatic418967fa.accept_19_18_10_5_1_12639 75 124 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 124 252 2 37 62 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 124 252
  (Polychromatic418967fa.accept_11_7_3_10_1_1461 73 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 124 252 4 18 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 124 252 (accept_3_5 71 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 124 252 2 35 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 124 252 (Polychromatic418967fa.accept_15_9_4_12_1_1611 69 124 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 124 252 4 17 31 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 124 252
  (Polychromatic418967fa.accept_10_7_4_2_1_903 67 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 124 252 2 33 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 124 252 (accept_3_5 65 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 124 252 4 16 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 124 252 (Polychromatic418967fa.accept_13_11_7_5_1_2314 63 124 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 124 252 2 31 62 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 124 252
  (Polychromatic418967fa.accept_15_1_4_12_1_2401 61 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 124 252 4 15 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 124 252 (accept_3_5 59 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 124 252 2 29 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 124 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 57 124 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 124 252 4 14 31 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 124 252
  (Polychromatic418967fa.accept_22_11_14_10_1_15280 55 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 54 124 252 2 27 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 53 124 252 (accept_3_5 53 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 124 252 4 13 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 124 252 (Polychromatic418967fa.accept_11_7_3_10_1_1461 51 124 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 124 252 2 25 62 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 124 252
  (Polychromatic418967fa.accept_19_11_10_5_1_5662 49 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 48 124 252 4 12 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 47 124 252 (accept_3_5 47 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 124 252 2 23 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 124 252 (Polychromatic418967fa.accept_19_7_10_5_1_3090 45 124 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 124 252 4 11 31 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 124 252
  (Polychromatic418967fa.accept_17_9_5_14_1_4277 43 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 124 252 2 21 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 124 252 (accept_3_5 41 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 124 252 4 10 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 124 252 (Polychromatic418967fa.accept_15_9_4_12_1_1611 39 124 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 124 252 2 19 62 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 124 252
  (Polychromatic418967fa.accept_10_7_4_2_1_903 37 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 124 252 4 9 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 124 252 (accept_3_5 35 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34
  124 252 2 17 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 33 124 252 (Polychromatic418967fa.accept_19_14_10_5_1_3073 33 124 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 124 252 4 8 31 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 124 252
  (Polychromatic418967fa.accept_15_1_4_12_1_2401 31 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 124 252 2 15 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 124 252 (accept_3_5 29 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 124 252 4 7 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 124 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 27 124 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 124 252 2 13 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 124 252 (Polychromatic418967fa.accept_13_12_7_5_1_3147
  25 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 124 252 4 6 31 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 124 252
  (accept_3_5 23 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 124 252 2 11 62 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 124 252
  (Polychromatic418967fa.accept_19_2_10_5_1_5639 21 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 124 252 4 5 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 124 252 (Polychromatic418967fa.accept_17_2_5_14_1_2068 19 124 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 124 252 2 9 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 124 252 (accept_3_5 17 124 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 16 124 252 4 4 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 124 252 (Polychromatic418967fa.accept_13_2_7_5_1_3189 15 124
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 124 252 2 7 62 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 124 252
  (Polychromatic418967fa.accept_19_13_10_5_1_11329 13 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 124 252 4 3 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 124 252 (accept_3_5 11 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 124 252 2 5 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 124 252 (Polychromatic418967fa.accept_15_9_4_12_1_1611 9 124 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 124 252 4 2 31 63 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 124 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 7
  124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 124 252 2 3 62 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 124 252 (accept_3_5 5
  124 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 124 252 4 1 31 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 124 252
  (Polychromatic418967fa.accept_19_3_10_5_1_4314 3 124 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 124 252 2 1 62 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 124 252 (Polychromatic418967fa.accept_15_1_4_12_1_2401 1 124 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 124
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 123 252 (allA_succ_of_accept 122 123 252 (Polychromatic418967fa.accept_11_1_2_10_1_1426 122 123 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 123 252
  (Polychromatic418967fa.accept_10_1_3_2_1_220 121 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 120 123 252 3 40 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 119 123 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 119 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 123 252
  (Polychromatic418967fa.accept_13_1_6_5_1_1610 118 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 117 123 252 3 39 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 116 123 252 (Polychromatic418967fa.accept_13_12_6_5_1_2335 116 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 123 252
  (Polychromatic418967fa.accept_10_5_3_2_1_899 115 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 123 252 3 38 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 123 252 (Polychromatic418967fa.accept_15_8_3_12_1_1657 113 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 123 252
  (Polychromatic418967fa.accept_15_7_3_12_1_365 112 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 111 123 252 3 37 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 110 123 252 (Polychromatic418967fa.accept_19_15_9_5_1_5656 110 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 123 252
  (Polychromatic418967fa.accept_17_7_4_14_1_2106 109 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 108 123 252 3 36 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 107 123 252 (Polychromatic418967fa.accept_13_3_6_5_1_2336 107 123 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 123 252
  (Polychromatic418967fa.accept_16_10_11_12_1_4835 106 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 105 123 252 3 35 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 104 123 252 (Polychromatic418967fa.accept_16_8_11_12_1_962 104 123 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 123 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 103 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 123 252 3 34 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 123 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 101 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 123 252
  (Polychromatic418967fa.accept_11_1_2_10_1_1426 100 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 99 123 252 3 33 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 98 123 252 (Polychromatic418967fa.accept_15_8_3_12_1_1657 98 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 123 252
  (Polychromatic418967fa.accept_15_7_3_12_1_365 97 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 123 252 3 32 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 123 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 95 123 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 123 252 (Polychromatic418967fa.accept_13_3_6_5_1_2336
  94 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 123 252 3 31 41 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 123 252
  (Polychromatic418967fa.accept_13_1_6_5_1_1610 92 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 123 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 91 123 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 123 252 3 30 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 123 252 (Polychromatic418967fa.accept_11_1_2_10_1_1426
  89 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 123 252
  (Polychromatic418967fa.accept_13_10_6_5_1_2297 88 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 123 252 3 29 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 123 252 (Polychromatic418967fa.accept_17_1_4_14_1_8058 86 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 123 252
  (Polychromatic418967fa.accept_10_5_3_2_1_899 85 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 123 252 3 28 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 123 252 (Polychromatic418967fa.accept_15_8_3_12_1_1657 83 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 123 252
  (Polychromatic418967fa.accept_13_4_6_5_1_2333 82 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 123 252 3 27 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 123 252 (Polychromatic418967fa.accept_19_4_9_5_1_8572 80 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 123 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 79 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 123 252 3 26 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 123 252 (Polychromatic418967fa.accept_13_12_6_5_1_2335 77 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 123 252
  (Polychromatic418967fa.accept_13_11_6_5_1_2339 76 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 123 252 3 25 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 123 252 (Polychromatic418967fa.accept_16_10_11_12_1_4835 74 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 123 252
  (Polychromatic418967fa.accept_15_13_3_12_1_1609 73 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 72 123 252 3 24 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 71 123 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 71 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 123 252
  (Polychromatic418967fa.accept_19_13_9_5_1_8541 70 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 123 252 3 23 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 123 252 (Polychromatic418967fa.accept_13_3_6_5_1_2336 68 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 123 252
  (Polychromatic418967fa.accept_11_1_2_10_1_1426 67 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 123 252 3 22 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 123 252 (Polychromatic418967fa.accept_10_5_3_2_1_899 65 123 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 123 252
  (Polychromatic418967fa.accept_13_12_6_5_1_2335 64 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 123 252 3 21 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 123 252 (Polychromatic418967fa.accept_13_10_6_5_1_2297 62 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 123 252
  (Polychromatic418967fa.accept_10_1_3_2_1_220 61 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 123 252 3 20 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 123 252 (Polychromatic418967fa.accept_23_13_8_22_1_15208 59 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 123 252
  (Polychromatic418967fa.accept_15_13_3_12_1_1609 58 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 57 123 252 3 19 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 56 123 252 (Polychromatic418967fa.accept_11_1_2_10_1_1426 56 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 123 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 55 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 123 252 3 18 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 123 252 (Polychromatic418967fa.accept_13_1_6_5_1_1610 53 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 123 252
  (Polychromatic418967fa.accept_15_7_3_12_1_365 52 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 123 252 3 17 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 123 252 (Polychromatic418967fa.accept_13_11_6_5_1_2339 50 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 123 252
  (Polychromatic418967fa.accept_13_10_6_5_1_2297 49 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 123 252 3 16 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 123 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 47 123 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 123 252
  (Polychromatic418967fa.accept_22_2_13_10_1_13758 46 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 45 123 252 3 15 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 44 123 252 (Polychromatic418967fa.accept_29_15_7_20_1_15318 44 123 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 123 252
  (Polychromatic418967fa.accept_13_4_6_5_1_2333 43 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 123 252 3 14 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 123 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 41 123 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 123 252 (Polychromatic418967fa.accept_13_1_6_5_1_1610
  40 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 123 252 3 13 41 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 123 252
  (Polychromatic418967fa.accept_13_12_6_5_1_2335 38 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 123 252 (Polychromatic418967fa.accept_13_11_6_5_1_2339 37 123 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 123 252 3 12 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 123 252 (Polychromatic418967fa.accept_10_5_3_2_1_899
  35 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 123 252
  (Polychromatic418967fa.accept_11_1_2_10_1_1426 34 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 123 252 3 11 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 123 252 (Polychromatic418967fa.accept_15_2_3_12_1_891 32 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 123 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 31 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 123 252 3 10 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 123 252 (Polychromatic418967fa.accept_13_3_6_5_1_2336 29 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 123 252
  (Polychromatic418967fa.accept_15_13_3_12_1_1609 28 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 27 123 252 3 9 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 26 123 252 (Polychromatic418967fa.accept_16_10_11_12_1_4835 26 123 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 123 252
  (Polychromatic418967fa.accept_10_5_3_2_1_899 25 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 123 252 3 8 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 123 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 23 123 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 123 252 (Polychromatic418967fa.accept_15_7_3_12_1_365 22 123
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 123 252 3 7 41 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 123 252
  (Polychromatic418967fa.accept_16_4_11_12_1_1775 20 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 123 252 (Polychromatic418967fa.accept_22_19_13_10_1_12177 19 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 123 252 3 6 41 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 123 252
  (Polychromatic418967fa.accept_13_4_6_5_1_2333 17 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 123 252 (Polychromatic418967fa.accept_13_3_6_5_1_2336 16 123 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 123 252 3 5 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 123 252 (Polychromatic418967fa.accept_13_1_6_5_1_1610
  14 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 123 252
  (Polychromatic418967fa.accept_15_13_3_12_1_1609 13 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 123 252 3 4 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 123 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 11 123 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 123 252
  (Polychromatic418967fa.accept_13_10_6_5_1_2297 10 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 123 252 3 3 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 123 252 (Polychromatic418967fa.accept_15_8_3_12_1_1657 8 123 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 123 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 7 123 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 123 252 3 2 41 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 123 252
  (Polychromatic418967fa.accept_10_5_3_2_1_899 5 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 123 252 (Polychromatic418967fa.accept_13_4_6_5_1_2333 4 123 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 123 252 3 1 41 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 123 252 (Polychromatic418967fa.accept_15_2_3_12_1_891 2 123 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 123 252
  (Polychromatic418967fa.accept_10_1_3_2_1_220 1 123 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 123
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 122 252 (allA_succ_of_accept 121 122 252 (accept_3_4 121 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 120 122 252 2 60 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 119 122 252 (Polychromatic418967fa.accept_11_9_1_10_1_920 119 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 118 122 252 2 59 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 117 122 252
  (Polychromatic418967fa.accept_16_5_10_12_1_4904 117 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 116 122 252 2 58 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 115 122 252 (accept_3_4 115 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 122 252 2 57 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 122 252 (Polychromatic418967fa.accept_17_11_3_14_1_6736 113 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 122 252 2 56 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 111 122 252
  (Polychromatic418967fa.accept_15_6_2_12_1_885 111 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 110 122 252 2 55 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 109 122 252 (accept_3_4 109 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 122 252 2 54 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 122 252 (Polychromatic418967fa.accept_16_11_10_12_1_4832 107 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 122 252 2 53 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 122 252
  (Polychromatic418967fa.accept_19_10_8_5_1_5689 105 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 104 122 252 2 52 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 103 122 252 (accept_3_4 103 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 122 252 2 51 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 122 252 (Polychromatic418967fa.accept_11_2_1_10_1_196 101 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 122 252 2 50 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 122 252
  (Polychromatic418967fa.accept_16_3_10_12_1_4814 99 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 98 122 252 2 49 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 97 122 252 (accept_3_4 97 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 122 252 2 48 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 122 252 (Polychromatic418967fa.accept_15_5_2_12_1_2543 95 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 122 252 2 47 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 122 252
  (Polychromatic418967fa.accept_15_3_2_12_1_2469 93 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 122 252 2 46 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 122 252 (accept_3_4 91 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 122 252 2 45 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 122 252 (Polychromatic418967fa.accept_15_14_2_12_1_2472 89 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 122 252 2 44 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 122 252
  (Polychromatic418967fa.accept_17_2_3_14_1_8043 87 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 122 252 2 43 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 122 252 (accept_3_4 85 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 122 252 2 42 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 122 252 (Polychromatic418967fa.accept_16_3_10_12_1_4814 83 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 122 252 2 41 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 122 252
  (Polychromatic418967fa.accept_15_6_2_12_1_885 81 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 122 252 2 40 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 122 252 (accept_3_4 79 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 122 252 2 39 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 122 252 (Polychromatic418967fa.accept_16_13_10_12_1_1811 77 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 122 252 2 38 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 122 252
  (Polychromatic418967fa.accept_11_9_1_10_1_920 75 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 122 252 2 37 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 122 252 (accept_3_4 73 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 122 252 2 36 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 122 252 (Polychromatic418967fa.accept_19_14_8_5_1_8606 71 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 122 252 2 35 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 122 252
  (Polychromatic418967fa.accept_16_5_10_12_1_4904 69 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 68 122 252 2 34 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 67 122 252 (accept_3_4 67 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 122 252 2 33 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 122 252 (Polychromatic418967fa.accept_15_5_2_12_1_2543 65 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 122 252 2 32 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 122 252
  (Polychromatic418967fa.accept_15_3_2_12_1_2469 63 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 122 252 2 31 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 122 252 (accept_3_4 61 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 122 252 2 30 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 122 252 (Polychromatic418967fa.accept_15_14_2_12_1_2472 59 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 122 252 2 29 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 122 252
  (Polychromatic418967fa.accept_11_2_1_10_1_196 57 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 122 252 2 28 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 122 252 (accept_3_4 55 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 122 252 2 27 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 122 252 (Polychromatic418967fa.accept_11_9_1_10_1_920 53 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 122 252 2 26 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 122 252
  (Polychromatic418967fa.accept_15_6_2_12_1_885 51 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 122 252 2 25 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 122 252 (accept_3_4 49 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 122 252 2 24 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 122 252 (Polychromatic418967fa.accept_20_7_2_12_1_6642 47 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 122 252 2 23 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 122 252
  (Polychromatic418967fa.accept_16_13_10_12_1_1811 45 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 44 122 252 2 22 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 43 122 252 (accept_3_4 43 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 122 252 2 21 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 122 252 (Polychromatic418967fa.accept_19_3_8_5_1_1875 41 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 122 252 2 20 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 122 252
  (Polychromatic418967fa.accept_20_19_2_12_1_2516 39 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 38 122 252 2 19 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 37 122 252 (accept_3_4 37 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 122 252 2 18 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 122 252 (Polychromatic418967fa.accept_11_2_1_10_1_196 35 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 122 252 2 17 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 122 252
  (Polychromatic418967fa.accept_15_3_2_12_1_2469 33 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 122 252 2 16 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 122 252 (accept_3_4 31 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 122 252 2 15 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 122 252 (Polychromatic418967fa.accept_15_14_2_12_1_2472 29 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 122 252 2 14 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 122 252
  (Polychromatic418967fa.accept_16_11_10_12_1_4832 27 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 26 122 252 2 13 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 25 122 252 (accept_3_4 25 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 122 252 2 12 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 122 252 (Polychromatic418967fa.accept_17_6_3_14_1_2078 23 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 122 252 2 11 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 122 252
  (Polychromatic418967fa.accept_15_6_2_12_1_885 21 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 122 252 2 10 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 122 252 (accept_3_4 19 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 122 252 2 9 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 122 252 (Polychromatic418967fa.accept_20_17_2_12_1_8168 17 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 122 252 2 8 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 122 252
  (Polychromatic418967fa.accept_17_15_3_14_1_4230 15 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 14 122 252 2 7 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 13 122 252 (accept_3_4 13 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 122 252 2 6 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 122 252 (Polychromatic418967fa.accept_16_11_10_12_1_4832 11 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 122 252 2 5 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 122 252
  (Polychromatic418967fa.accept_11_9_1_10_1_920 9 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 122 252 2 4 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 122 252 (accept_3_4 7 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 122
  252 2 3 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  122 252 (Polychromatic418967fa.accept_15_5_2_12_1_2543 5 122 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 122 252 2 2 61 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 122 252 (Polychromatic418967fa.accept_15_3_2_12_1_2469 3 122 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 122 252 2 1 61 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 122 252 (accept_3_4 1 122 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 122
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 121 252 (allA_succ_of_accept 120 121 252 (Polychromatic418967fa.accept_16_8_9_12_1_1737 120 121 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 121 252 (accept_3_5 119 121 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 121 252 (Polychromatic418967fa.accept_13_1_4_5_1_113
  118 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 121 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 117 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 116 121 252 (accept_3_5 116 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  115 121 252 (Polychromatic418967fa.accept_16_3_9_12_1_4831 115 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 114 121 252 (Polychromatic418967fa.accept_13_10_4_5_1_2331 114 121 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 121 252 (accept_3_5 113 121 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 121 252
  (Polychromatic418967fa.accept_19_17_7_5_1_1883 112 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 121 252 (Polychromatic418967fa.accept_20_11_1_12_1_3803 111 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 121 252 (accept_3_5 110 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 121 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 109 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 121 252
  (Polychromatic418967fa.accept_19_13_7_5_1_5712 108 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 121 252 (accept_3_5 107 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 121 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 106 121 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 121 252 (Polychromatic418967fa.accept_13_1_4_5_1_113 105 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 121 252 (accept_3_5 104 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 121 252
  (Polychromatic418967fa.accept_10_3_1_2_1_521 103 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 102 121 252 (Polychromatic418967fa.accept_22_14_11_10_1_5824 102 121 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 121 252 (accept_3_5 101 121 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 100 121 252 (Polychromatic418967fa.accept_13_9_4_5_1_1651 100 121 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 121 252
  (Polychromatic418967fa.accept_10_9_1_2_1_522 99 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 121 252 (accept_3_5 98 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 121 252 (Polychromatic418967fa.accept_13_6_4_5_1_2330 97 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 121 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 96 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 121 252 (accept_3_5 95 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 121 252 (Polychromatic418967fa.accept_15_4_1_12_1_914 94 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 121 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 93 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 121 252 (accept_3_5 92 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 121 252 (Polychromatic418967fa.accept_20_11_1_12_1_3803 91 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 121 252 (Polychromatic418967fa.accept_13_12_4_5_1_1637 90 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 121 252 (accept_3_5 89 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 121 252 (Polychromatic418967fa.accept_13_10_4_5_1_2331 88 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 121 252
  (Polychromatic418967fa.accept_13_9_4_5_1_1651 87 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 121 252 (accept_3_5 86 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 121 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 85 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 121 252 (Polychromatic418967fa.accept_13_6_4_5_1_2330 84 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 121 252 (accept_3_5 83 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 121 252 (Polychromatic418967fa.accept_16_2_9_12_1_46 82 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 121 252
  (Polychromatic418967fa.accept_22_15_11_10_1_15317 81 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 121 252 (accept_3_5 80 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 121 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 79 121 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 121 252 (Polychromatic418967fa.accept_19_2_7_5_1_3067 78 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 121 252 (accept_3_5 77 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 121 252
  (Polychromatic418967fa.accept_10_6_1_2_1_874 76 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 121 252 (Polychromatic418967fa.accept_13_10_4_5_1_2331 75 121 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 121 252 (accept_3_5 74 121 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 121 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 73 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 121 252
  (Polychromatic418967fa.accept_16_8_9_12_1_1737 72 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 121 252 (accept_3_5 71 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 121 252 (Polychromatic418967fa.accept_19_13_7_5_1_5712 70 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 121 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 69 121 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 121 252 (accept_3_5 68 121 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 121 252 (Polychromatic418967fa.accept_13_2_4_5_1_3152 67 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 121 252
  (Polychromatic418967fa.accept_10_6_1_2_1_874 66 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 121 252 (accept_3_5 65 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 121 252 (Polychromatic418967fa.accept_13_12_4_5_1_1637 64 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 121 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 63 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 121 252 (accept_3_5 62 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 121 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 61 121 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 121 252
  (Polychromatic418967fa.accept_19_3_7_5_1_12632 60 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 121 252 (accept_3_5 59 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 121 252 (Polychromatic418967fa.accept_13_6_4_5_1_2330 58 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 121 252 (Polychromatic418967fa.accept_25_7_21_2_1_15316 57 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 121 252 (accept_3_5 56 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 121 252 (Polychromatic418967fa.accept_19_17_7_5_1_1883 55 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 121 252
  (Polychromatic418967fa.accept_13_2_4_5_1_3152 54 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 121 252 (accept_3_5 53 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 121 252 (Polychromatic418967fa.accept_16_4_9_12_1_4829 52 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 121 252 (Polychromatic418967fa.accept_13_12_4_5_1_1637 51 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 121 252 (accept_3_5 50 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 121 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 49 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 121 252
  (Polychromatic418967fa.accept_13_9_4_5_1_1651 48 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 121 252 (accept_3_5 47 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 121 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 46 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 121 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 45 121 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 121 252 (accept_3_5 44 121 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 121 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 43 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 121 252
  (Polychromatic418967fa.accept_24_18_1_12_1_15315 42 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 121 252 (accept_3_5 41 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 121 252 (Polychromatic418967fa.accept_13_1_4_5_1_113 40 121 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 121 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 39 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 121 252 (accept_3_5 38 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 121 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 37 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 121 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 36 121 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 121 252 (accept_3_5 35 121 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 121 252 (Polychromatic418967fa.accept_15_4_1_12_1_914 34 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 121 252
  (Polychromatic418967fa.accept_10_3_1_2_1_521 33 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 121 252 (accept_3_5 32 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 121 252 (Polychromatic418967fa.accept_19_12_7_5_1_5725 31 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 121 252 (Polychromatic418967fa.accept_22_8_11_10_1_5822 30 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 121 252 (accept_3_5 29 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 121 252 (Polychromatic418967fa.accept_13_2_4_5_1_3152 28 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 121 252
  (Polychromatic418967fa.accept_13_1_4_5_1_113 27 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 121 252 (accept_3_5 26 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 121 252 (Polychromatic418967fa.accept_13_12_4_5_1_1637 25 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 121 252 (Polychromatic418967fa.accept_16_8_9_12_1_1737 24 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 121 252 (accept_3_5 23 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 121 252 (Polychromatic418967fa.accept_13_9_4_5_1_1651 22 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 121 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 21 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 121 252 (accept_3_5 20 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 121 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 19 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 121 252 (Polychromatic418967fa.accept_16_2_9_12_1_46 18 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 121 252 (accept_3_5 17 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 121 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 16 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 121 252
  (Polychromatic418967fa.accept_13_2_4_5_1_3152 15 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 121 252 (accept_3_5 14 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 121 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 13 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 121 252 (Polychromatic418967fa.accept_13_12_4_5_1_1637 12 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 121 252 (accept_3_5 11 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 121 252 (Polychromatic418967fa.accept_13_10_4_5_1_2331 10 121
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 121 252
  (Polychromatic418967fa.accept_10_9_1_2_1_522 9 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 121 252 (accept_3_5 8 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  121 252 (Polychromatic418967fa.accept_22_7_11_10_1_15314 7 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 121 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 6 121 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 121 252 (accept_3_5 5 121 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 121 252 (Polychromatic418967fa.accept_15_4_1_12_1_914 4 121 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 121 252
  (Polychromatic418967fa.accept_10_3_1_2_1_521 3 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 121 252 (accept_3_5 2 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  121 252 (Polychromatic418967fa.accept_13_1_4_5_1_113 1 121 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 121
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 120 252 (allA_succ_of_accept 119 120 252 (Polychromatic418967fa.accept_13_2_3_5_1_2294 119 120 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 118 120 252 2 59 60 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 117 120 252 3 39 40 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 116 120 252 4 29 30 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 120 252
  (Polychromatic418967fa.accept_13_11_3_5_1_982 115 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 120 252 6 19 20 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 120 252 (Polychromatic418967fa.accept_13_9_3_5_1_1605 113 120 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 120 252 4 28 30 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 111 120 252 3 37 40 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 110 120 252 2 55 60 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 120 252
  (Polychromatic418967fa.accept_16_13_8_12_1_2723 109 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 108 120 252 12 9 10 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 107 120 252 (Polychromatic418967fa.accept_16_11_8_12_1_1767 107 120 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 120 252 2 53 60 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 105 120 252 3 35 40 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 104 120 252 4 26 30
  63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 120 252
  (Polychromatic418967fa.accept_16_7_8_12_1_4902 103 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 120 252 6 17 20 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 120 252 (Polychromatic418967fa.accept_16_5_8_12_1_1766 101 120 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 120 252 4 25 30 63 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 99 120 252 3 33 40 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 98 120 252 2 49 60
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 120 252
  (Polychromatic418967fa.accept_13_6_3_5_1_3167 97 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 120 252 12 8 10 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 120 252 (Polychromatic418967fa.accept_16_15_8_12_1_2737 95 120 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 120 252 2 47 60 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 93 120 252 3 31 40 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 92 120 252 4 23 30 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 120 252
  (Polychromatic418967fa.accept_16_11_8_12_1_1767 91 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 90 120 252 6 15 20 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 89 120 252 (Polychromatic418967fa.accept_13_11_3_5_1_982 89 120 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 120 252 4 22 30 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 120 252 3 29 40 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 120 252 2 43 60 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 120 252
  (Polychromatic418967fa.accept_16_5_8_12_1_1766 85 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 120 252 12 7 10 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 120 252 (Polychromatic418967fa.accept_16_3_8_12_1_2736 83 120 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 120 252 2 41 60 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 120 252 3 27 40 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 120 252 4 20 30 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 120 252
  (Polychromatic418967fa.accept_13_1_3_5_1_140 79 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 120 252 6 13 20 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 120 252 (Polychromatic418967fa.accept_16_13_8_12_1_2723 77 120 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 120 252 4 19 30 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 120 252 3 25 40 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 120 252 2 37 60 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 120 252
  (Polychromatic418967fa.accept_13_8_3_5_1_1636 73 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 120 252 12 6 10 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 120 252 (Polychromatic418967fa.accept_13_6_3_5_1_3167 71 120 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 120 252 2 35 60 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 120 252 3 23 40 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 120 252 4 17 30 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 120 252
  (Polychromatic418967fa.accept_13_2_3_5_1_2294 67 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 120 252 6 11 20 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 120 252 (Polychromatic418967fa.accept_16_1_8_12_1_405 65 120 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 120 252 4 16 30 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 120 252 3 21 40 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 120 252 2 31 60 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 120 252
  (Polychromatic418967fa.accept_13_9_3_5_1_1605 61 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 120 252 12 5 10 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 120 252 (Polychromatic418967fa.accept_16_11_8_12_1_1767 59 120 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 120 252 2 29 60 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 120 252 3 19 40 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 120 252 4 14 30 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 120 252
  (Polychromatic418967fa.accept_16_7_8_12_1_4902 55 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 120 252 6 9 20 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 120 252 (Polychromatic418967fa.accept_13_1_3_5_1_140 53 120 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 120 252 4 13 30 63 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 120 252 3 17 40 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 120 252 2 25 60 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 120 252
  (Polychromatic418967fa.accept_16_1_8_12_1_405 49 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 120 252 12 4 10 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 120 252 (Polychromatic418967fa.accept_13_8_3_5_1_1636 47 120 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 120 252 2 23 60 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 120 252 3 15 40 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 120 252 4 11 30 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 120 252
  (Polychromatic418967fa.accept_16_11_8_12_1_1767 43 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 42 120 252 6 7 20 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 41 120 252 (Polychromatic418967fa.accept_13_2_3_5_1_2294 41 120 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 120 252 4 10 30 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 120 252 3 13 40 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 120 252 2 19 60 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 120 252
  (Polychromatic418967fa.accept_13_11_3_5_1_982 37 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 120 252 12 3 10 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 120 252 (Polychromatic418967fa.accept_13_9_3_5_1_1605 35 120 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 120 252 2 17 60 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 120 252 3 11 40 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 120 252 4 8 30 63 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 120 252
  (Polychromatic418967fa.accept_16_15_8_12_1_2737 31 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 30 120 252 6 5 20 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 120 252 (Polychromatic418967fa.accept_16_13_8_12_1_2723 29 120 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 120 252 4 7 30 63 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 120 252 3 9 40 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 120 252 2 13 60 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 120 252
  (Polychromatic418967fa.accept_16_9_8_12_1_979 25 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 120 252 12 2 10 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 120 252 (Polychromatic418967fa.accept_16_7_8_12_1_4902 23 120 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 120 252 2 11 60 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 120 252 3 7 40 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 120 252 4 5 30 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 120 252
  (Polychromatic418967fa.accept_13_6_3_5_1_3167 19 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 120 252 6 3 20 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 120 252 (Polychromatic418967fa.accept_16_1_8_12_1_405 17 120 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 120 252 4 4 30 63 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 120 252 3 5 40 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 120 252 2 7 60 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 120 252
  (Polychromatic418967fa.accept_16_13_8_12_1_2723 13 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 120 252 12 1 10 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 120 252 (Polychromatic418967fa.accept_13_11_3_5_1_982 11 120 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 120 252 2 5 60 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 120 252 3 3 40 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 120 252 4 2 30 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 120 252
  (Polychromatic418967fa.accept_16_7_8_12_1_4902 7 120 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 120 252 6 1 20 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 120 252 (Polychromatic418967fa.accept_16_5_8_12_1_1766 5 120 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 120 252 4 1 30 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 120 252 3 1 40 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 120 252 2 1 60 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 120 252 (Polychromatic418967fa.accept_13_1_3_5_1_140 1 120 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 120
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 119 252 (allA_succ_of_accept 118 119 252 (accept_3_4 118 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 117 119 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887 117 119 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 119 252
  (Polychromatic418967fa.accept_13_12_2_5_1_1634 116 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 115 119 252 (accept_3_4 115 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 114 119 252 (Polychromatic418967fa.accept_13_10_2_5_1_1633 114 119 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 119 252
  (Polychromatic418967fa.accept_13_9_2_5_1_2310 113 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 119 252 7 16 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 119 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 111 119 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 119 252
  (Polychromatic418967fa.accept_23_18_4_22_1_13672 110 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 119 252 (accept_3_4 109 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 108 119 252 (Polychromatic418967fa.accept_13_4_2_5_1_4045 108 119 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 119 252 (Polychromatic418967fa.accept_8_3_7_4_1_42
  107 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 119 252 (accept_3_4
  106 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 105 119 252 7 15 17 36 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 104 119 252
  (Polychromatic418967fa.accept_16_8_7_12_1_7207 104 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 119 252 (accept_3_4 103 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 102 119 252 (Polychromatic418967fa.accept_20_2_19_12_1_2500 102 119 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 119 252 (Polychromatic418967fa.accept_10_1_9_2_1_45
  101 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 119 252 (accept_3_4
  100 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 119 252
  (Polychromatic418967fa.accept_8_3_7_4_1_42 99 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 119 252 7 14 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 119 252 (accept_3_4 97 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 96 119 252 (Polychromatic418967fa.accept_11_8_9_10_1_503 96 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 119 252 (Polychromatic418967fa.accept_13_4_2_5_1_4045 95 119
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 119 252 (accept_3_4 94 119
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 119 252
  (Polychromatic418967fa.accept_20_13_19_12_1_5143 93 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 119 252 (Polychromatic418967fa.accept_15_2_14_12_1_2453 92 119 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 91 119 252 7 13 17 36 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 90 119 252
  (Polychromatic418967fa.accept_13_12_2_5_1_1634 90 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 119 252 (Polychromatic418967fa.accept_11_1_9_10_1_184 89 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 119 252 (accept_3_4 88 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 119 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887 87 119 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 119 252
  (Polychromatic418967fa.accept_15_11_14_12_1_2458 86 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 85 119 252 (accept_3_4 85 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 119 252 7 12 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 119 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 83 119 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 119 252 (accept_3_4 82 119 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 119 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 81 119 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 119 252
  (Polychromatic418967fa.accept_24_8_23_12_1_15313 80 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 119 252 (accept_3_4 79 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 119 252 (Polychromatic418967fa.accept_11_1_9_10_1_184 78 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 77 119 252 7 11 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 76 119 252 (accept_3_4 76 119 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 119 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 75 119 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 119 252
  (Polychromatic418967fa.accept_11_8_9_10_1_503 74 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 119 252 (accept_3_4 73 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 119 252 (Polychromatic418967fa.accept_13_7_2_5_1_2344 72 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 119 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 71 119 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 119 252 7 10 17 36 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 119 252
  (Polychromatic418967fa.accept_13_4_2_5_1_4045 69 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 119 252 (Polychromatic418967fa.accept_13_3_2_5_1_1632 68 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 119 252 (accept_3_4 67 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 119 252 (Polychromatic418967fa.accept_16_2_7_12_1_3793 66 119 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 119 252
  (Polychromatic418967fa.accept_22_21_9_10_1_15312 65 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 119 252 (accept_3_4 64 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 119 252 7 9 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 119 252 (Polychromatic418967fa.accept_13_10_2_5_1_1633 62 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 119 252 (accept_3_4 61 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 119 252 (Polychromatic418967fa.accept_25_10_19_2_1_4420 60 119 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 119 252
  (Polychromatic418967fa.accept_8_3_7_4_1_42 59 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 119 252 (accept_3_4 58 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 119 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887 57 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 56 119 252 7 8 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 55 119 252 (accept_3_4 55 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 119 252 (Polychromatic418967fa.accept_15_9_14_12_1_913 54 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 119 252 (Polychromatic418967fa.accept_16_5_7_12_1_7206 53 119
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 119 252 (accept_3_4 52 119
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 119 252
  (Polychromatic418967fa.accept_8_3_7_4_1_42 51 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 119 252 (Polychromatic418967fa.accept_16_2_7_12_1_3793 50 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 49 119 252 7 7 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 48 119 252 (Polychromatic418967fa.accept_13_9_2_5_1_2310
  48 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 119 252
  (Polychromatic418967fa.accept_10_7_9_2_1_1887 47 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 119 252 (accept_3_4 46 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 119 252 (Polychromatic418967fa.accept_11_1_9_10_1_184 45 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 119 252 (Polychromatic418967fa.accept_23_21_4_22_1_15311 44 119 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 119 252 (accept_3_4 43 119 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 119 252 7 6 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 119 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 41
  119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 119 252 (accept_3_4 40
  119 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 119 252
  (Polychromatic418967fa.accept_15_9_14_12_1_913 39 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 119 252 (Polychromatic418967fa.accept_13_12_2_5_1_1634 38 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 119 252 (accept_3_4 37 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 119 252 (Polychromatic418967fa.accept_13_10_2_5_1_1633 36 119 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 35 119 252 7 5 17 36 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 34 119 252 (accept_3_4 34 119 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 119 252 (Polychromatic418967fa.accept_13_7_2_5_1_2344
  33 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 119 252
  (Polychromatic418967fa.accept_15_2_14_12_1_2453 32 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 119 252 (accept_3_4 31 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 119 252 (Polychromatic418967fa.accept_11_8_9_10_1_503 30 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 119 252 (Polychromatic418967fa.accept_13_3_2_5_1_1632 29 119
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 119 252 7 4 17 36 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 119 252
  (Polychromatic418967fa.accept_8_3_7_4_1_42 27 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 119 252 (Polychromatic418967fa.accept_15_11_14_12_1_2458 26 119 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 119 252 (accept_3_4 25 119 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 119 252 (Polychromatic418967fa.accept_15_9_14_12_1_913 24 119 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 119 252
  (Polychromatic418967fa.accept_11_1_9_10_1_184 23 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 119 252 (accept_3_4 22 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21
  119 252 7 3 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept
  20 119 252 (Polychromatic418967fa.accept_13_7_2_5_1_2344 20 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 119 252 (accept_3_4 19 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 119 252 (Polychromatic418967fa.accept_16_2_7_12_1_3793 18 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 119 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887 17 119
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 119 252 (accept_3_4 16 119
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 119 252
  (Polychromatic418967fa.accept_27_15_11_9_1_15310 15 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 14 119 252 7 2 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 13 119 252 (accept_3_4 13 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 119 252 (Polychromatic418967fa.accept_11_1_9_10_1_184 12 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 119 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 11 119 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 119 252 (accept_3_4 10 119 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 119 252 (Polychromatic418967fa.accept_13_9_2_5_1_2310
  9 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 119 252
  (Polychromatic418967fa.accept_11_8_9_10_1_503 8 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 7 119 252 7 1 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 6 119 252 (Polychromatic418967fa.accept_24_6_23_12_1_8462 6 119 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 119 252 (Polychromatic418967fa.accept_16_5_7_12_1_7206 5 119
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 119 252 (accept_3_4 4 119 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 119 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 3
  119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 119 252
  (Polychromatic418967fa.accept_15_2_14_12_1_2453 2 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 119 252 (accept_3_4 1 119 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 119
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 118 252 (allA_succ_of_accept 117 118 252 (Polychromatic418967fa.accept_17_15_16_14_1_4291 117 118 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 116 118 252 2 58 59 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 118 252
  (Polychromatic418967fa.accept_10_5_8_2_1_517 115 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 118 252 2 57 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 118 252 (accept_3_5 113 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 118 252 2 56 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 118 252 (Polychromatic418967fa.accept_23_19_3_22_1_13660 111 118 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 118 252 2 55 59 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 118 252
  (Polychromatic418967fa.accept_25_9_18_2_1_15309 109 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 108 118 252 2 54 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 107 118 252 (accept_3_5 107 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 118 252 2 53 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 105 118 252 (Polychromatic418967fa.accept_10_5_8_2_1_517 105 118 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 118 252 2 52 59 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 118 252
  (Polychromatic418967fa.accept_13_12_1_5_1_1650 103 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 118 252 2 51 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 118 252 (accept_3_5 101 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 118 252 2 50 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 118 252 (Polychromatic418967fa.accept_13_8_1_5_1_3176 99 118 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 118 252 2 49 59 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 118 252
  (Polychromatic418967fa.accept_11_9_8_10_1_934 97 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 118 252 2 48 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 118 252 (accept_3_5 95 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 118 252 2 47 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 118 252 (Polychromatic418967fa.accept_15_3_13_12_1_348 93 118 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 118 252 2 46 59 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 118 252
  (Polychromatic418967fa.accept_15_1_13_12_1_347 91 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 118 252 2 45 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 118 252 (accept_3_5 89 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 118 252 2 44 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 118 252 (Polychromatic418967fa.accept_13_9_1_5_1_964 87 118 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 118 252 2 43 59 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 118 252
  (Polychromatic418967fa.accept_10_5_8_2_1_517 85 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 118 252 2 42 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 118 252 (accept_3_5 83 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 118 252 2 41 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 118 252 (Polychromatic418967fa.accept_13_3_1_5_1_499 81 118 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 118 252 2 40 59 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 118 252
  (Polychromatic418967fa.accept_17_11_16_14_1_6760 79 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 78 118 252 2 39 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 77 118 252 (accept_3_5 77 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 118 252 2 38 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 118 252 (Polychromatic418967fa.accept_10_5_8_2_1_517 75 118 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 118 252 2 37 59 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 118 252
  (Polychromatic418967fa.accept_13_8_1_5_1_3176 73 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 118 252 2 36 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 118 252 (accept_3_5 71 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 118 252 2 35 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 118 252 (Polychromatic418967fa.accept_13_4_1_5_1_1628 69 118 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 118 252 2 34 59 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 118 252
  (Polychromatic418967fa.accept_44_23_30_32_1_15308 67 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 66 118 252 2 33 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 65 118 252 (accept_3_5 65 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 118 252 2 32 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 118 252 (Polychromatic418967fa.accept_15_3_13_12_1_348 63 118 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 118 252 2 31 59 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 118 252
  (Polychromatic418967fa.accept_13_9_1_5_1_964 61 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 118 252 2 30 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 118 252 (accept_3_5 59 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 118 252 2 29 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 118 252 (Polychromatic418967fa.accept_23_11_3_22_1_13670 57 118 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 118 252 2 28 59 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 118 252
  (Polychromatic418967fa.accept_10_5_8_2_1_517 55 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 118 252 2 27 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 118 252 (accept_3_5 53 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 118 252 2 26 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 118 252 (Polychromatic418967fa.accept_13_12_1_5_1_1650 51 118 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 118 252 2 25 59 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 118 252
  (Polychromatic418967fa.accept_17_15_16_14_1_4291 49 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 48 118 252 2 24 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 47 118 252 (accept_3_5 47 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 118 252 2 23 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 118 252 (Polychromatic418967fa.accept_10_5_8_2_1_517 45 118 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 118 252 2 22 59 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 118 252
  (Polychromatic418967fa.accept_13_4_1_5_1_1628 43 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 118 252 2 21 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 118 252 (accept_3_5 41 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 118 252 2 20 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 118 252 (Polychromatic418967fa.accept_19_1_4_5_1_4313 39 118 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 118 252 2 19 59 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 118 252
  (Polychromatic418967fa.accept_19_18_4_5_1_5723 37 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 118 252 2 18 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 118 252 (accept_3_5 35 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 118 252 2 17 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 118 252 (Polychromatic418967fa.accept_15_3_13_12_1_348 33 118 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 118 252 2 16 59 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 118 252
  (Polychromatic418967fa.accept_11_9_8_10_1_934 31 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 118 252 2 15 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 118 252 (accept_3_5 29 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 118 252 2 14 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 27 118 252 (Polychromatic418967fa.accept_19_8_4_5_1_8569 27 118 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 118 252 2 13 59 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 118 252
  (Polychromatic418967fa.accept_10_5_8_2_1_517 25 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 118 252 2 12 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 118 252 (accept_3_5 23 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 118 252 2 11 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 118 252 (Polychromatic418967fa.accept_13_8_1_5_1_3176 21 118 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 118 252 2 10 59 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 118 252
  (Polychromatic418967fa.accept_13_6_1_5_1_3988 19 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 118 252 2 9 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 118 252 (accept_3_5 17 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 118 252 2 8 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 15 118 252 (Polychromatic418967fa.accept_10_5_8_2_1_517 15 118 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 118 252 2 7 59 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 118 252
  (Polychromatic418967fa.accept_23_13_3_22_1_3745 13 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 118 252 2 6 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 118 252 (accept_3_5 11 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 118 252 2 5 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 118 252 (Polychromatic418967fa.accept_11_9_8_10_1_934 9 118 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 118 252 2 4 59 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 118 252
  (Polychromatic418967fa.accept_22_7_8_10_1_15185 7 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 118 252 2 3 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 118 252 (accept_3_5 5 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 118
  252 2 2 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3
  118 252 (Polychromatic418967fa.accept_13_3_1_5_1_499 3 118 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 2 118 252 2 1 59 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 1 118 252 (Polychromatic418967fa.accept_15_1_13_12_1_347 1 118 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 118
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 117 252 (allA_succ_of_accept 116 117 252 (Polychromatic418967fa.accept_16_4_5_12_1_2749 116 117 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 117 252
  (Polychromatic418967fa.accept_10_5_7_2_1_516 115 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 117 252 3 38 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 117 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 113 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 117 252
  (Polychromatic418967fa.accept_19_17_3_5_1_3088 112 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 111 117 252 3 37 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 110 117 252 (Polychromatic418967fa.accept_25_10_17_2_1_15307 110 117 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 117 252
  (Polychromatic418967fa.accept_10_9_7_2_1_887 109 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 117 252 9 12 13 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 117 252 (Polychromatic418967fa.accept_20_7_17_12_1_11156 107 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 117 252
  (Polychromatic418967fa.accept_16_10_5_12_1_4925 106 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 105 117 252 3 35 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 104 117 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 104 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 117 252
  (Polychromatic418967fa.accept_16_7_5_12_1_4824 103 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 117 252 3 34 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 117 252 (Polychromatic418967fa.accept_17_16_15_14_1_6747 101 117 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 117 252
  (Polychromatic418967fa.accept_16_4_5_12_1_2749 100 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 99 117 252 9 11 13 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 98 117 252 (Polychromatic418967fa.accept_26_20_13_18_1_15306 98 117 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 117 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 97 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 117 252 3 32 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 117 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 95 117 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 117 252 (Polychromatic418967fa.accept_10_4_7_2_1_211
  94 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 117 252 3 31 39 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 117 252
  (Polychromatic418967fa.accept_19_16_3_5_1_5684 92 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 117 252 (Polychromatic418967fa.accept_11_3_7_10_1_180 91 117 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 117 252 9 10 13 28 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 117 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 89
  117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 117 252
  (Polychromatic418967fa.accept_16_8_5_12_1_3812 88 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 117 252 3 29 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 117 252 (Polychromatic418967fa.accept_19_10_3_5_1_11346 86 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 117 252
  (Polychromatic418967fa.accept_10_5_7_2_1_516 85 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 117 252 3 28 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 117 252 (Polychromatic418967fa.accept_19_7_3_5_1_8585 83 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 117 252
  (Polychromatic418967fa.accept_19_6_3_5_1_9897 82 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 117 252 9 9 13 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 80 117 252 (Polychromatic418967fa.accept_11_3_7_10_1_180 80 117 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 117 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 79 117
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 117 252 3 26 39 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 117 252
  (Polychromatic418967fa.accept_19_1_3_5_1_3092 77 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 117 252 (Polychromatic418967fa.accept_25_1_17_2_1_15305 76 117 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 117 252 3 25 39 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 117 252
  (Polychromatic418967fa.accept_10_4_7_2_1_211 74 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 117 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 73 117 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 117 252 9 8 13 28 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 117 252 (Polychromatic418967fa.accept_16_7_5_12_1_4824
  71 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 117 252
  (Polychromatic418967fa.accept_22_4_7_10_1_12171 70 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 69 117 252 3 23 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 68 117 252 (Polychromatic418967fa.accept_16_4_5_12_1_2749 68 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 117 252
  (Polychromatic418967fa.accept_17_16_15_14_1_6747 67 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 66 117 252 3 22 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 65 117 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 65 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 117 252
  (Polychromatic418967fa.accept_10_4_7_2_1_211 64 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 117 252 9 7 13 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 117 252 (Polychromatic418967fa.accept_20_2_17_12_1_5178 62 117 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 117 252
  (Polychromatic418967fa.accept_22_17_7_10_1_15304 61 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 60 117 252 3 20 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 59 117 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 59 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 117 252
  (Polychromatic418967fa.accept_11_3_7_10_1_180 58 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 117 252 3 19 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 117 252 (Polychromatic418967fa.accept_16_8_5_12_1_3812 56 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 117 252
  (Polychromatic418967fa.accept_10_5_7_2_1_516 55 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 117 252 9 6 13 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 117 252 (Polychromatic418967fa.accept_25_3_17_2_1_15303 53 117 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 117 252
  (Polychromatic418967fa.accept_16_4_5_12_1_2749 52 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 117 252 3 17 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 117 252 (Polychromatic418967fa.accept_17_16_15_14_1_6747 50 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 117 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 49 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 117 252 3 16 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 117 252 (Polychromatic418967fa.accept_11_3_7_10_1_180 47 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 117 252
  (Polychromatic418967fa.accept_17_12_15_14_1_6746 46 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 45 117 252 9 5 13 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 44 117 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 44 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 117 252
  (Polychromatic418967fa.accept_22_21_7_10_1_5821 43 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 42 117 252 3 14 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 41 117 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 41 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 117 252
  (Polychromatic418967fa.accept_16_8_5_12_1_3812 40 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 117 252 3 13 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 117 252 (Polychromatic418967fa.accept_22_16_7_10_1_7356 38 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 117 252
  (Polychromatic418967fa.accept_17_3_15_14_1_4219 37 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 36 117 252 9 4 13 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 35 117 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 35 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 117 252
  (Polychromatic418967fa.accept_10_4_7_2_1_211 34 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 117 252 3 11 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 117 252 (Polychromatic418967fa.accept_26_6_13_18_1_15192 32 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 117 252
  (Polychromatic418967fa.accept_24_7_21_12_1_10224 31 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 30 117 252 3 10 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 117 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 29 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 117 252
  (Polychromatic418967fa.accept_23_5_2_22_1_15302 28 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 27 117 252 9 3 13 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 26 117 252 (Polychromatic418967fa.accept_16_10_5_12_1_4925 26 117 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 117 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 25 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 117 252 3 8 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 117 252 (Polychromatic418967fa.accept_16_7_5_12_1_4824 23 117 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 117 252 (Polychromatic418967fa.accept_20_2_17_12_1_5178 22 117
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 117 252 3 7 39 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 117 252
  (Polychromatic418967fa.accept_16_4_5_12_1_2749 20 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 117 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 19 117 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 117 252 9 2 13 28 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 117 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 17
  117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 117 252
  (Polychromatic418967fa.accept_17_16_15_14_1_6747 16 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 15 117 252 3 5 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 14 117 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 14 117 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 117 252
  (Polychromatic418967fa.accept_29_13_1_20_1_15301 13 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 117 252 3 4 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 117 252 (Polychromatic418967fa.accept_22_11_7_10_1_15300 11 117 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 117 252
  (Polychromatic418967fa.accept_16_10_5_12_1_4925 10 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 9 117 252 9 1 13 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 8 117 252 (Polychromatic418967fa.accept_16_8_5_12_1_3812 8 117 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 117 252 (Polychromatic418967fa.accept_16_7_5_12_1_4824
  7 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 117 252 3 2 39 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 117 252
  (Polychromatic418967fa.accept_10_5_7_2_1_516 5 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 117 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 4 117 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 117 252 3 1 39 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 117 252 (Polychromatic418967fa.accept_19_2_3_5_1_5721 2 117 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 117 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 1 117 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 117
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 116 252 (allA_succ_of_accept 115 116 252 (accept_3_4 115 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 116 252 2 57 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 116 252 (Polychromatic418967fa.accept_15_8_11_12_1_1626 113 116 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 116 252 4 28 29 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 111 116 252
  (Polychromatic418967fa.accept_10_1_6_2_1_867 111 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 110 116 252 2 55 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 109 116 252 (accept_3_4 109 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 116 252 4 27 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 116 252 (Polychromatic418967fa.accept_16_11_4_12_1_1760 107 116 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 116 252 2 53 58 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 116 252
  (Polychromatic418967fa.accept_13_1_12_5_1_1601 105 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 104 116 252 4 26 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 103 116 252 (accept_3_4 103 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 116 252 2 51 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 116 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 101 116 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 116 252 4 25 29 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 116 252
  (Polychromatic418967fa.accept_13_8_12_5_1_1604 99 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 116 252 2 49 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 116 252 (accept_3_4 97 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 116 252 4 24 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 116 252 (Polychromatic418967fa.accept_13_4_12_5_1_476 95 116 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 116 252 2 47 58 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 116 252
  (Polychromatic418967fa.accept_11_5_6_10_1_1432 93 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 116 252 4 23 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 116 252 (accept_3_4 91 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 116 252 2 45 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 116 252 (Polychromatic418967fa.accept_15_14_11_12_1_4440 89 116 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 116 252 4 22 29 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 116 252
  (Polychromatic418967fa.accept_16_7_4_12_1_1806 87 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 116 252 2 43 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 116 252 (accept_3_4 85 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 116 252 4 21 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 116 252 (Polychromatic418967fa.accept_15_8_11_12_1_1626 83 116 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 116 252 2 41 58 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 116 252
  (Polychromatic418967fa.accept_10_1_6_2_1_867 81 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 116 252 4 20 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 116 252 (accept_3_4 79 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 116 252 2 39 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 116 252 (Polychromatic418967fa.accept_16_13_4_12_1_1805 77 116 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 116 252 4 19 29 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 116 252
  (Polychromatic418967fa.accept_16_11_4_12_1_1760 75 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 74 116 252 2 37 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 73 116 252 (accept_3_4 73 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 116 252 4 18 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 116 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 71 116 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 116 252 2 35 58 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 116 252
  (Polychromatic418967fa.accept_13_4_12_5_1_476 69 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 116 252 4 17 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 116 252 (accept_3_4 67 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 116 252 2 33 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 116 252 (Polychromatic418967fa.accept_16_1_4_12_1_376 65 116 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 116 252 4 16 29 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 116 252
  (Polychromatic418967fa.accept_16_15_4_12_1_2731 63 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 62 116 252 2 31 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 61 116 252 (accept_3_4 61 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 116 252 4 15 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 116 252 (Polychromatic418967fa.accept_13_7_12_5_1_1603 59 116 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 116 252 2 29 58 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 116 252
  (Polychromatic418967fa.accept_16_9_4_12_1_4896 57 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 116 252 4 14 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 116 252 (accept_3_4 55 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 116 252 2 27 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 116 252 (Polychromatic418967fa.accept_13_1_12_5_1_1601 53 116 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 116 252 4 13 29 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 116 252
  (Polychromatic418967fa.accept_10_1_6_2_1_867 51 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 116 252 2 25 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 116 252 (accept_3_4 49 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 116 252 4 12 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 116 252 (Polychromatic418967fa.accept_13_8_12_5_1_1604 47 116 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 116 252 2 23 58 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 116 252
  (Polychromatic418967fa.accept_13_6_12_5_1_2304 45 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 116 252 4 11 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 116 252 (accept_3_4 43 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 116 252 2 21 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 116 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 41 116 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 116 252 4 10 29 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 116 252
  (Polychromatic418967fa.accept_16_7_4_12_1_1806 39 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 116 252 2 19 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 116 252 (accept_3_4 37 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 116 252 4 9 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 116 252 (Polychromatic418967fa.accept_16_3_4_12_1_3799 35 116 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 116 252 2 17 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 116 252 (Polychromatic418967fa.accept_13_7_12_5_1_1603
  33 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 116 252 4 8 29 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 116 252
  (accept_3_4 31 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 116 252 2 15 58 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 116 252
  (Polychromatic418967fa.accept_15_14_11_12_1_4440 29 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 28 116 252 4 7 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 27 116 252 (Polychromatic418967fa.accept_11_5_6_10_1_1432 27 116 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 116 252 2 13 58 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 116 252 (accept_3_4 25 116 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 116 252 4 6 29 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 116 252
  (Polychromatic418967fa.accept_15_8_11_12_1_1626 23 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 22 116 252 2 11 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 21 116 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 21 116 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 116 252 4 5 29 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 116 252 (accept_3_4 19 116 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 116 252 2 9 58 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 116 252
  (Polychromatic418967fa.accept_13_4_12_5_1_476 17 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 116 252 4 4 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 15 116 252 (Polychromatic418967fa.accept_13_2_12_5_1_1602 15 116 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 116 252 2 7 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 116 252 (accept_3_4 13 116 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 12 116 252 4 3 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 116 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 11 116 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 116 252 2 5 58 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 116 252
  (Polychromatic418967fa.accept_16_9_4_12_1_4896 9 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 116 252 4 2 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 116 252 (accept_3_4 7 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 116
  252 2 3 58 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  116 252 (Polychromatic418967fa.accept_11_5_6_10_1_1432 5 116 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 116 252 4 1 29 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 3 116 252 (Polychromatic418967fa.accept_16_3_4_12_1_3799 3 116 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 116 252 2 1 58 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 116 252 (accept_3_4 1 116 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 116
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 115 252 (allA_succ_of_accept 114 115 252 (Polychromatic418967fa.accept_11_4_5_10_1_926 114 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 115 252 (accept_3_5 113 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 115 252 (Polychromatic418967fa.accept_15_7_10_12_1_2403 112
  115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 115 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 111 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 115 252 (accept_3_5 110 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 115 252 (Polychromatic418967fa.accept_25_9_15_2_1_15299 109 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 108 115 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 108 115 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 115 252 (accept_3_5 107 115 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 115 252
  (Polychromatic418967fa.accept_16_10_3_12_1_1758 106 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 115 252 (Polychromatic418967fa.accept_11_6_5_10_1_2724 105 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 115 252 (accept_3_5 104 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 115 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 103 115
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 115 252
  (Polychromatic418967fa.accept_24_6_19_12_1_11904 102 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 115 252 (accept_3_5 101 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 115 252 (Polychromatic418967fa.accept_16_4_3_12_1_4892 100 115 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 115 252
  (Polychromatic418967fa.accept_15_9_10_12_1_1625 99 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 115 252 (accept_3_5 98 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 115 252 (Polychromatic418967fa.accept_10_7_5_2_1_880 97 115 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 115 252 (Polychromatic418967fa.accept_15_6_10_12_1_2538 96 115
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 115 252 (accept_3_5 95 115
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 115 252
  (Polychromatic418967fa.accept_11_6_5_10_1_2724 94 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 93 115 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 93 115 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 115 252 (accept_3_5 92 115 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 91 115 252 (Polychromatic418967fa.accept_19_15_1_5_1_3013 91 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 115 252
  (Polychromatic418967fa.accept_16_10_3_12_1_1758 90 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 115 252 (accept_3_5 89 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 115 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 88 115 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 115 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 87 115 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 115 252 (accept_3_5 86 115 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 115 252
  (Polychromatic418967fa.accept_13_7_11_5_1_2302 85 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 115 252 (Polychromatic418967fa.accept_13_6_11_5_1_133 84 115 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 115 252 (accept_3_5 83 115 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 115 252 (Polychromatic418967fa.accept_15_7_10_12_1_2403 82 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 115 252
  (Polychromatic418967fa.accept_11_4_5_10_1_926 81 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 115 252 (accept_3_5 80 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 115 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 79 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 115 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 78 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 115 252 (accept_3_5 77 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 115 252 (Polychromatic418967fa.accept_24_4_19_12_1_10276 76
  115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 115 252
  (Polychromatic418967fa.accept_19_18_1_5_1_5720 75 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 115 252 (accept_3_5 74 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 115 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 73 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 115 252 (Polychromatic418967fa.accept_11_6_5_10_1_2724 72 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 115 252 (accept_3_5 71 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 115 252 (Polychromatic418967fa.accept_11_4_5_10_1_926 70 115
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 115 252
  (Polychromatic418967fa.accept_15_9_10_12_1_1625 69 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 115 252 (accept_3_5 68 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 115 252 (Polychromatic418967fa.accept_10_7_5_2_1_880 67 115 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 115 252 (Polychromatic418967fa.accept_15_6_10_12_1_2538 66 115
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 115 252 (accept_3_5 65 115
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 115 252
  (Polychromatic418967fa.accept_24_16_19_12_1_8458 64 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 115 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 63 115 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 115 252 (accept_3_5 62 115 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 115 252 (Polychromatic418967fa.accept_11_6_5_10_1_2724 61 115 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 115 252
  (Polychromatic418967fa.accept_19_3_1_5_1_8549 60 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 115 252 (accept_3_5 59 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 115 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 58 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 115 252 (Polychromatic418967fa.accept_10_7_5_2_1_880 57 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 115 252 (accept_3_5 56 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 115 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 55 115 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 115 252
  (Polychromatic418967fa.accept_15_9_10_12_1_1625 54 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 115 252 (accept_3_5 53 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 115 252 (Polychromatic418967fa.accept_15_7_10_12_1_2403 52 115 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 115 252
  (Polychromatic418967fa.accept_15_6_10_12_1_2538 51 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 115 252 (accept_3_5 50 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 115 252 (Polychromatic418967fa.accept_31_18_22_4_1_15298 49 115 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 115 252 (Polychromatic418967fa.accept_10_8_5_2_1_881
  48 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 115 252 (accept_3_5 47
  115 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 115 252
  (Polychromatic418967fa.accept_13_7_11_5_1_2302 46 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 115 252 (Polychromatic418967fa.accept_13_6_11_5_1_133 45 115 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 115 252 (accept_3_5 44 115 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 115 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 43 115 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 115 252
  (Polychromatic418967fa.accept_13_3_11_5_1_2348 42 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 115 252 (accept_3_5 41 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 115 252 (Polychromatic418967fa.accept_16_8_3_12_1_1819 40 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 115 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 39 115 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 115 252 (accept_3_5 38 115 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 115 252 (Polychromatic418967fa.accept_10_7_5_2_1_880 37 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 115 252
  (Polychromatic418967fa.accept_15_6_10_12_1_2538 36 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 115 252 (accept_3_5 35 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 115 252 (Polychromatic418967fa.accept_19_15_1_5_1_3013 34 115 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 115 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 33 115 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 115 252 (accept_3_5 32 115 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 115 252 (Polychromatic418967fa.accept_8_7_3_4_1_404
  31 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 115 252
  (Polychromatic418967fa.accept_20_10_15_12_1_11131 30 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 115 252 (accept_3_5 29 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 115 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 28 115 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 115 252 (Polychromatic418967fa.accept_10_7_5_2_1_880 27 115
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 115 252 (accept_3_5 26 115
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 115 252
  (Polychromatic418967fa.accept_16_9_3_12_1_1802 25 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 115 252 (Polychromatic418967fa.accept_15_9_10_12_1_1625 24 115 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 115 252 (accept_3_5 23 115 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 115 252 (Polychromatic418967fa.accept_15_7_10_12_1_2403 22 115 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 115 252
  (Polychromatic418967fa.accept_15_6_10_12_1_2538 21 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 115 252 (accept_3_5 20 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 115 252 (Polychromatic418967fa.accept_13_6_11_5_1_133 19 115 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 115 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 18 115
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 115 252 (accept_3_5 17 115
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 115 252
  (Polychromatic418967fa.accept_13_3_11_5_1_2348 16 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 115 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 15 115 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 115 252 (accept_3_5 14 115 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 115 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 13 115 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 115 252
  (Polychromatic418967fa.accept_19_12_1_5_1_9924 12 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 115 252 (accept_3_5 11 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 115 252 (Polychromatic418967fa.accept_16_10_3_12_1_1758 10 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 115 252 (Polychromatic418967fa.accept_15_9_10_12_1_1625 9 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 115 252 (accept_3_5 8 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 115 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 7 115 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 115 252
  (Polychromatic418967fa.accept_11_6_5_10_1_2724 6 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 115 252 (accept_3_5 5 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  115 252 (Polychromatic418967fa.accept_11_4_5_10_1_926 4 115 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 115 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 3 115 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 115 252 (accept_3_5 2 115 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 115 252 (Polychromatic418967fa.accept_17_1_13_14_1_478 1 115 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 115
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 114 252 (allA_succ_of_accept 113 114 252 (Polychromatic418967fa.accept_16_1_2_12_1_1757 113 114 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 114 252 2 56 57 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 111 114 252 3 37 38 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 110 114 252 2 55 57
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 114 252
  (Polychromatic418967fa.accept_15_4_9_12_1_2495 109 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 108 114 252 6 18 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 107 114 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 107 114 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 114 252 2 53 57 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 105 114 252 3 35 38 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 104 114 252 2 52 57 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 114 252
  (Polychromatic418967fa.accept_16_7_2_12_1_1754 103 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 114 252 6 17 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 114 252 (Polychromatic418967fa.accept_24_5_18_12_1_15296 101 114 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 114 252 2 50 57 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 99 114 252 3 33 38 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 98 114 252 2 49 57
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 114 252
  (Polychromatic418967fa.accept_10_7_4_2_1_903 97 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 114 252 6 16 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 114 252 (Polychromatic418967fa.accept_13_4_10_5_1_1644 95 114 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 114 252 2 47 57 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 93 114 252 3 31 38 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 92 114 252 2 46 57 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 114 252
  (Polychromatic418967fa.accept_24_19_18_12_1_15297 91 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 90 114 252 6 15 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 89 114 252 (Polychromatic418967fa.accept_15_14_9_12_1_2498 89 114 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 114 252 2 44 57 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 114 252 3 29 38 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 114 252 2 43 57
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 114 252
  (Polychromatic418967fa.accept_15_10_9_12_1_2497 85 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 84 114 252 6 14 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 83 114 252 (Polychromatic418967fa.accept_17_15_12_14_1_2087 83 114 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 114 252 2 41 57 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 114 252 3 27 38 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 114 252 2 40 57
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 114 252
  (Polychromatic418967fa.accept_15_4_9_12_1_2495 79 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 114 252 6 13 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 114 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 77 114 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 114 252 2 38 57 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 114 252 3 25 38 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 114 252 2 37 57 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 114 252
  (Polychromatic418967fa.accept_13_8_10_5_1_977 73 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 114 252 6 12 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 114 252 (Polychromatic418967fa.accept_11_5_4_10_1_524 71 114 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 114 252 2 35 57 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 114 252 3 23 38 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 114 252 2 34 57 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 114 252
  (Polychromatic418967fa.accept_10_7_4_2_1_903 67 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 114 252 6 11 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 114 252 (Polychromatic418967fa.accept_15_5_9_12_1_1599 65 114 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 114 252 2 32 57 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 114 252 3 21 38 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 114 252 2 31 57 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 114 252
  (Polychromatic418967fa.accept_22_17_4_10_1_7339 61 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 60 114 252 6 10 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 59 114 252 (Polychromatic418967fa.accept_15_14_9_12_1_2498 59 114 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 114 252 2 29 57 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 114 252 3 19 38 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 114 252 2 28 57
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 114 252
  (Polychromatic418967fa.accept_15_10_9_12_1_2497 55 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 54 114 252 6 9 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 53 114 252 (Polychromatic418967fa.accept_24_5_18_12_1_15296 53 114 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 114 252 2 26 57 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 114 252 3 17 38 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 114 252 2 25 57
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 114 252
  (Polychromatic418967fa.accept_11_5_4_10_1_524 49 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 114 252 6 8 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 114 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 47 114 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 114 252 2 23 57 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 114 252 3 15 38 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 114 252 2 22 57 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 114 252
  (Polychromatic418967fa.accept_13_4_10_5_1_1644 43 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 114 252 6 7 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 114 252 (Polychromatic418967fa.accept_13_2_10_5_1_1643 41 114 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 114 252 2 20 57 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 114 252 3 13 38 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 114 252 2 19 57 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 114 252
  (Polychromatic418967fa.accept_10_7_4_2_1_903 37 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 114 252 6 6 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 114 252 (Polychromatic418967fa.accept_15_5_9_12_1_1599 35 114 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 114 252 2 17 57 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 114 252 3 11 38 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 114 252 2 16 57 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 114 252
  (Polychromatic418967fa.accept_16_15_2_12_1_1799 31 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 30 114 252 6 5 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 114 252 (Polychromatic418967fa.accept_15_14_9_12_1_2498 29 114 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 114 252 2 14 57 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 114 252 3 9 38 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 114 252 2 13 57 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 114 252
  (Polychromatic418967fa.accept_15_10_9_12_1_2497 25 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 24 114 252 6 4 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 23 114 252 (Polychromatic418967fa.accept_16_7_2_12_1_1754 23 114 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 114 252 2 11 57 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 114 252 3 7 38 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 114 252 2 10 57 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 114 252
  (Polychromatic418967fa.accept_13_6_10_5_1_1648 19 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 114 252 6 3 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 114 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 17 114 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 114 252 2 8 57 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 114 252 3 5 38 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 114 252 2 7 57 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 114 252
  (Polychromatic418967fa.accept_24_13_18_12_1_3288 13 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 114 252 6 2 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 114 252 (Polychromatic418967fa.accept_17_11_12_14_1_5431 11 114 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 114 252 2 5 57 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 114 252 3 3 38 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 114 252 2 4 57 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 114 252
  (Polychromatic418967fa.accept_10_7_4_2_1_903 7 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 114 252 6 1 19 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 114 252 (Polychromatic418967fa.accept_11_5_4_10_1_524 5 114 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 114 252 2 2 57 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 114 252 3 1 38 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 114 252 2 1 57 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 114 252 (Polychromatic418967fa.accept_16_1_2_12_1_1757
  1 114 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 114
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 113 252 (allA_succ_of_accept 112 113 252 (accept_3_4 112 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 111 113 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 111 113 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 113 252 (Polychromatic418967fa.accept_15_5_8_12_1_2435 110
  113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 113 252 (accept_3_4 109
  113 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 113 252
  (Polychromatic418967fa.accept_13_4_9_5_1_1641 108 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 113 252 (Polychromatic418967fa.accept_13_3_9_5_1_2340 107 113 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 113 252 (accept_3_4 106 113 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 105 113 252 (Polychromatic418967fa.accept_10_5_3_2_1_899 105 113 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 113 252
  (Polychromatic418967fa.accept_16_8_1_12_1_984 104 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 113 252 (accept_3_4 103 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 113 252 (Polychromatic418967fa.accept_24_6_17_12_1_6681 102 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 101 113 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 101 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 113 252 (accept_3_4 100 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 113 252 (Polychromatic418967fa.accept_19_4_18_5_1_929 99 113
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 113 252
  (Polychromatic418967fa.accept_16_2_1_12_1_3798 98 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 113 252 (accept_3_4 97 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 113 252 (Polychromatic418967fa.accept_19_1_18_5_1_5705 96 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 113 252 (Polychromatic418967fa.accept_10_5_3_2_1_899 95 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 113 252 (accept_3_4 94 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 113 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 93 113 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 113 252
  (Polychromatic418967fa.accept_13_1_9_5_1_1598 92 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 113 252 (accept_3_4 91 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 113 252 (Polychromatic418967fa.accept_20_10_13_12_1_9726 90 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 89 113 252 (Polychromatic418967fa.accept_19_13_18_5_1_8619 89 113 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 113 252 (accept_3_4 88 113 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 113 252
  (Polychromatic418967fa.accept_22_21_3_10_1_5763 87 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 113 252 (Polychromatic418967fa.accept_15_11_8_12_1_4437 86 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 113 252 (accept_3_4 85 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 113 252 (Polychromatic418967fa.accept_11_7_3_10_1_1461 84 113
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 113 252
  (Polychromatic418967fa.accept_20_3_13_12_1_5218 83 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 113 252 (accept_3_4 82 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 81 113 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 81 113 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 113 252 (Polychromatic418967fa.accept_13_2_9_5_1_959 80 113
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 113 252 (accept_3_4 79 113
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 113 252
  (Polychromatic418967fa.accept_15_3_8_12_1_900 78 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 113 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 77 113 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 113 252 (accept_3_4 76 113 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 113 252 (Polychromatic418967fa.accept_10_5_3_2_1_899 75 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 113 252
  (Polychromatic418967fa.accept_19_17_18_5_1_3012 74 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 113 252 (accept_3_4 73 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 113 252 (Polychromatic418967fa.accept_16_8_1_12_1_984 72 113 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 113 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 71 113
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 113 252 (accept_3_4 70 113
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 113 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 69 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 113 252 (Polychromatic418967fa.accept_13_3_9_5_1_2340 68 113 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 113 252 (accept_3_4 67 113 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 113 252 (Polychromatic418967fa.accept_13_1_9_5_1_1598 66 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 113 252
  (Polychromatic418967fa.accept_10_5_3_2_1_899 65 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 113 252 (accept_3_4 64 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 113 252 (Polychromatic418967fa.accept_15_3_8_12_1_900 63 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 113 252 (Polychromatic418967fa.accept_11_7_3_10_1_1461 62 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 113 252 (accept_3_4 61 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 113 252 (Polychromatic418967fa.accept_22_16_3_10_1_5739 60 113
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 113 252
  (Polychromatic418967fa.accept_16_11_1_12_1_1795 59 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 113 252 (accept_3_4 58 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 113 252 (Polychromatic418967fa.accept_22_13_3_10_1_15260 57 113 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 113 252 (Polychromatic418967fa.accept_13_4_9_5_1_1641
  56 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 113 252 (accept_3_4 55
  113 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 113 252
  (Polychromatic418967fa.accept_13_2_9_5_1_959 54 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 113 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 53 113 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 113 252 (accept_3_4 52 113 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 113 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 51 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 113 252
  (Polychromatic418967fa.accept_15_5_8_12_1_2435 50 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 113 252 (accept_3_4 49 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 113 252 (Polychromatic418967fa.accept_15_3_8_12_1_900 48 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 113 252 (Polychromatic418967fa.accept_19_9_18_5_1_7101 47 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 113 252 (accept_3_4 46 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 113 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 45 113 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 113 252
  (Polychromatic418967fa.accept_19_6_18_5_1_5630 44 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 113 252 (accept_3_4 43 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 113 252 (Polychromatic418967fa.accept_13_3_9_5_1_2340 42 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 113 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 41 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 113 252 (accept_3_4 40 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 113 252 (Polychromatic418967fa.accept_19_1_18_5_1_5705 39 113
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 113 252
  (Polychromatic418967fa.accept_22_16_3_10_1_5739 38 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 113 252 (accept_3_4 37 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 113 252 (Polychromatic418967fa.accept_16_4_1_12_1_1792 36 113 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 113 252 (Polychromatic418967fa.accept_10_5_3_2_1_899 35 113
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 113 252 (accept_3_4 34 113
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 113 252
  (Polychromatic418967fa.accept_15_3_8_12_1_900 33 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 113 252 (Polychromatic418967fa.accept_19_13_18_5_1_8619 32 113 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 113 252 (accept_3_4 31 113 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 113 252 (Polychromatic418967fa.accept_13_4_9_5_1_1641 30 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 113 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 29 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 113 252 (accept_3_4 28 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 113 252 (Polychromatic418967fa.accept_13_1_9_5_1_1598 27 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 113 252 (Polychromatic418967fa.accept_15_11_8_12_1_4437 26 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 113 252 (accept_3_4 25 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 113 252 (Polychromatic418967fa.accept_16_8_1_12_1_984 24 113
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 113 252
  (Polychromatic418967fa.accept_19_4_18_5_1_929 23 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 113 252 (accept_3_4 22 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 113 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 21 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 113 252 (Polychromatic418967fa.accept_15_5_8_12_1_2435 20 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 113 252 (accept_3_4 19 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 113 252 (Polychromatic418967fa.accept_11_7_3_10_1_1461 18 113
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 113 252
  (Polychromatic418967fa.accept_13_4_9_5_1_1641 17 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 113 252 (accept_3_4 16 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 113 252 (Polychromatic418967fa.accept_10_5_3_2_1_899 15 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 113 252 (Polychromatic418967fa.accept_13_1_9_5_1_1598 14 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 113 252 (accept_3_4 13 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 113 252 (Polychromatic418967fa.accept_17_12_11_14_1_3120 12
  113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 113 252
  (Polychromatic418967fa.accept_10_1_3_2_1_220 11 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 113 252 (accept_3_4 10 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  113 252 (Polychromatic418967fa.accept_19_9_18_5_1_7101 9 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 113 252 (Polychromatic418967fa.accept_16_8_1_12_1_984 8 113 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 113 252 (accept_3_4 7 113 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 113 252 (Polychromatic418967fa.accept_19_6_18_5_1_5630 6 113 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 113 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 5 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 113 252 (accept_3_4 4 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  113 252 (Polychromatic418967fa.accept_13_3_9_5_1_2340 3 113 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 113 252 (Polychromatic418967fa.accept_13_2_9_5_1_959 2 113 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 113 252 (accept_3_4 1 113 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 113
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 112 252 (allA_succ_of_accept 111 112 252 (Polychromatic418967fa.accept_11_1_2_10_1_1426 111 112 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 112 252 2 55 56 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 112 252
  (Polychromatic418967fa.accept_15_4_7_12_1_5538 109 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 108 112 252 4 27 28 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 107 112 252 (accept_3_5 107 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 112 252 2 53 56 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 105 112 252 7 15 16 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 104 112 252 4 26 28 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 112 252 (Polychromatic418967fa.accept_13_12_8_5_1_976 103 112
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 112 252 2 51 56 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 112 252 (accept_3_5
  101 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 112 252 4 25 28 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 112 252
  (Polychromatic418967fa.accept_25_24_12_2_1_15295 99 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 98 112 252 14 7 8 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 97 112 252 (Polychromatic418967fa.accept_19_2_17_5_1_5643 97 112 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 112 252 4 24 28 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 112 252 (accept_3_5 95 112 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 112 252 2 47 56 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 112 252
  (Polychromatic418967fa.accept_15_3_7_12_1_372 93 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 112 252 4 23 28 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 91 112 252 7 13 16 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 90 112 252 2 45 56 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 112 252 (accept_3_5 89 112 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 88 112 252 4 22 28 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 87 112 252 (Polychromatic418967fa.accept_19_11_17_5_1_8609 87 112 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 112 252 2 43 56 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 112 252
  (Polychromatic418967fa.accept_15_10_7_12_1_2490 85 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 84 112 252 28 3 4 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 112 252 (accept_3_5 83 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 112 252 2 41 56 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 112 252 (Polychromatic418967fa.accept_13_3_8_5_1_974 81 112 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 112 252 4 20 28 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 112 252
  (Polychromatic418967fa.accept_13_1_8_5_1_2315 79 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 112 252 2 39 56 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 77 112 252 7 11 16 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 76 112 252 4 19 28 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 112 252 (Polychromatic418967fa.accept_13_10_8_5_1_1616 75 112
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 112 252 2 37 56 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 112 252
  (Polychromatic418967fa.accept_17_5_10_14_1_2083 73 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 72 112 252 4 18 28 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 71 112 252 (accept_3_5 71 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 112 252 14 5 8 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 69 112 252 (Polychromatic418967fa.accept_17_1_10_14_1_1173 69 112 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 112 252 4 17 28 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 112 252
  (Polychromatic418967fa.accept_11_1_2_10_1_1426 67 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 112 252 2 33 56 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 112 252 (accept_3_5 65 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 112 252 4 16 28 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 63 112 252 7 9 16 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 62 112 252 2 31 56 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 61 112 252 (Polychromatic418967fa.accept_24_13_16_12_1_10137 61 112 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 112 252 4 15 28 63 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 112 252 (accept_3_5 59
  112 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 112 252 2 29 56 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 112 252
  (Polychromatic418967fa.accept_22_13_2_10_1_15294 57 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 56 112 252 28 2 4 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 112 252 (Polychromatic418967fa.accept_13_3_8_5_1_974 55 112 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 112 252 2 27 56 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 112 252 (accept_3_5 53 112 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 112 252 4 13 28 63 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 112 252 (Polychromatic418967fa.accept_13_12_8_5_1_976
  51 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 112 252 2 25 56 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 49 112 252 7 7 16 36
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 48 112 252 4 12 28
  63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 112 252
  (accept_3_5 47 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 112 252 2 23 56 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 112 252
  (Polychromatic418967fa.accept_11_1_2_10_1_1426 45 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 112 252 4 11 28 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 112 252 (Polychromatic418967fa.accept_22_21_2_10_1_10682 43 112 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 112 252 14 3 8 18 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 112 252 (accept_3_5 41 112 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 112 252 4 10 28 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 112 252
  (Polychromatic418967fa.accept_17_5_10_14_1_2083 39 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 38 112 252 2 19 56 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 37 112 252 (Polychromatic418967fa.accept_19_18_17_5_1_4343 37 112 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 112 252 4 9 28 63 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 35 112 252 7 5 16 36 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 34 112 252 2 17 56 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 112 252
  (Polychromatic418967fa.accept_15_3_7_12_1_372 33 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 112 252 4 8 28 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 31 112 252 (Polychromatic418967fa.accept_19_12_17_5_1_5702 31 112 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 112 252 2 15 56 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 112 252 (accept_3_5 29 112 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 112 252 28 1 4 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 112 252 (Polychromatic418967fa.accept_13_1_8_5_1_2315 27 112
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 112 252 2 13 56 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 112 252
  (Polychromatic418967fa.accept_13_12_8_5_1_976 25 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 112 252 4 6 28 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 112 252 (accept_3_5 23 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22
  112 252 2 11 56 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd
  21 112 252 7 3 16 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd
  20 112 252 4 5 28 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 112 252 (Polychromatic418967fa.accept_15_4_7_12_1_5538 19 112 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 112 252 2 9 56 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 112 252 (accept_3_5 17 112 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 16 112 252 4 4 28 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 112 252 (Polychromatic418967fa.accept_19_15_17_5_1_3052 15 112
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 112 252 14 1 8 18 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 112 252
  (Polychromatic418967fa.accept_17_13_10_14_1_4211 13 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 112 252 4 3 28 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 112 252 (accept_3_5 11 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 112 252 2 5 56 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 112 252 (Polychromatic418967fa.accept_29_9_25_20_1_15293 9 112 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 112 252 4 2 28 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 7 112 252 7 1 16 36 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 6 112 252 2 3 56 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 112 252 (accept_3_5 5 112 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 112 252 4 1 28 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 112 252 (Polychromatic418967fa.accept_13_3_8_5_1_974 3 112 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 112 252 2 1 56 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 112 252
  (Polychromatic418967fa.accept_11_1_2_10_1_1426 1 112 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 112
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 111 252 (allA_succ_of_accept 110 111 252 (Polychromatic418967fa.accept_15_5_6_12_1_916 110 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 111 252
  (Polychromatic418967fa.accept_10_9_1_2_1_522 109 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 111 252 3 36 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 111 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 107 111 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 111 252 (Polychromatic418967fa.accept_10_6_1_2_1_874
  106 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 105 111 252 3 35 37 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 104 111 252
  (Polychromatic418967fa.accept_16_8_15_12_1_1747 104 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 111 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 103 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 111 252 3 34 37 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 111 252
  (Polychromatic418967fa.accept_11_2_1_10_1_196 101 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 111 252 (Polychromatic418967fa.accept_15_10_6_12_1_1645 100 111 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 99 111 252 3 33 37 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 111 252
  (Polychromatic418967fa.accept_16_2_15_12_1_1744 98 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 97 111 252 (Polychromatic418967fa.accept_11_9_1_10_1_920 97 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 111 252 3 32 37 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 111 252
  (Polychromatic418967fa.accept_15_5_6_12_1_916 95 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 111 252 (Polychromatic418967fa.accept_23_2_19_22_1_7026 94 111 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 111 252 3 31 37 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 111 252
  (Polychromatic418967fa.accept_15_2_6_12_1_1613 92 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 111 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 91 111 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 111 252 3 30 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 111 252 (Polychromatic418967fa.accept_10_9_1_2_1_522
  89 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 111 252
  (Polychromatic418967fa.accept_16_8_15_12_1_1747 88 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 87 111 252 3 29 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 86 111 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 86 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 111 252
  (Polychromatic418967fa.accept_15_10_6_12_1_1645 85 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 84 111 252 3 28 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 83 111 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 83 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 111 252
  (Polychromatic418967fa.accept_15_7_6_12_1_1614 82 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 111 252 3 27 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 111 252 (Polychromatic418967fa.accept_13_2_7_5_1_3189 80 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 111 252
  (Polychromatic418967fa.accept_10_9_1_2_1_522 79 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 111 252 3 26 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 111 252 (Polychromatic418967fa.accept_13_12_7_5_1_3147 77 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 111 252
  (Polychromatic418967fa.accept_10_6_1_2_1_874 76 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 111 252 3 25 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 111 252 (Polychromatic418967fa.accept_27_20_3_9_1_13396 74 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 111 252
  (Polychromatic418967fa.accept_10_3_1_2_1_521 73 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 111 252 3 24 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 111 252 (Polychromatic418967fa.accept_19_14_16_5_1_5668 71 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 111 252
  (Polychromatic418967fa.accept_15_10_6_12_1_1645 70 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 69 111 252 3 23 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 68 111 252 (Polychromatic418967fa.accept_11_2_1_10_1_196 68 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 111 252
  (Polychromatic418967fa.accept_8_3_7_4_1_42 67 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 111 252 3 22 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 111 252 (Polychromatic418967fa.accept_15_5_6_12_1_916 65 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 111 252
  (Polychromatic418967fa.accept_11_9_1_10_1_920 64 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 111 252 3 21 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 111 252 (Polychromatic418967fa.accept_15_2_6_12_1_1613 62 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 111 252
  (Polychromatic418967fa.accept_16_13_15_12_1_1748 61 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 60 111 252 3 20 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 59 111 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 59 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 111 252
  (Polychromatic418967fa.accept_19_1_16_5_1_5671 58 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 111 252 3 19 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 111 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 56 111 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 111 252
  (Polychromatic418967fa.accept_15_10_6_12_1_1645 55 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 54 111 252 3 18 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 53 111 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 53 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 111 252
  (Polychromatic418967fa.accept_15_7_6_12_1_1614 52 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 111 252 3 17 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 111 252 (Polychromatic418967fa.accept_13_11_7_5_1_2314 50 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 111 252
  (Polychromatic418967fa.accept_10_9_1_2_1_522 49 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 111 252 3 16 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 111 252 (Polychromatic418967fa.accept_15_2_6_12_1_1613 47 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 111 252
  (Polychromatic418967fa.accept_10_6_1_2_1_874 46 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 111 252 3 15 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 111 252 (Polychromatic418967fa.accept_27_17_3_9_1_13394 44 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 111 252
  (Polychromatic418967fa.accept_8_3_7_4_1_42 43 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 111 252 3 14 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 111 252 (Polychromatic418967fa.accept_13_2_7_5_1_3189 41 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 111 252
  (Polychromatic418967fa.accept_15_10_6_12_1_1645 40 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 39 111 252 3 13 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 38 111 252 (Polychromatic418967fa.accept_13_12_7_5_1_3147 38 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 111 252
  (Polychromatic418967fa.accept_13_11_7_5_1_2314 37 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 111 252 3 12 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 111 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 35 111 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 111 252
  (Polychromatic418967fa.accept_16_2_15_12_1_1744 34 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 33 111 252 3 11 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 32 111 252 (Polychromatic418967fa.accept_15_2_6_12_1_1613 32 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 111 252
  (Polychromatic418967fa.accept_11_9_1_10_1_920 31 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 111 252 3 10 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 111 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 29 111 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 111 252 (Polychromatic418967fa.accept_13_2_7_5_1_3189
  28 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 111 252 3 9 37 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 111 252
  (Polychromatic418967fa.accept_10_6_1_2_1_874 26 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 111 252 (Polychromatic418967fa.accept_13_12_7_5_1_3147 25 111 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 111 252 3 8 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 111 252 (Polychromatic418967fa.accept_10_3_1_2_1_521
  23 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 111 252
  (Polychromatic418967fa.accept_15_7_6_12_1_1614 22 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 111 252 3 7 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 111 252 (Polychromatic418967fa.accept_11_9_1_10_1_920 20 111 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 111 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 19 111 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 111 252 3 6 37 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 111 252
  (Polychromatic418967fa.accept_15_2_6_12_1_1613 17 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 111 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 16 111 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 111 252 3 5 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 111 252
  (Polychromatic418967fa.accept_19_14_16_5_1_5668 14 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 111 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 13 111 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 111 252 3 4 37 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 111 252
  (Polychromatic418967fa.accept_8_3_7_4_1_42 11 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 111 252 (Polychromatic418967fa.accept_15_10_6_12_1_1645 10 111 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 111 252 3 3 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 111 252 (Polychromatic418967fa.accept_16_8_15_12_1_1747
  8 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 111 252
  (Polychromatic418967fa.accept_15_7_6_12_1_1614 7 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 111 252 3 2 37 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 111 252 (Polychromatic418967fa.accept_15_5_6_12_1_916 5 111 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 111 252 (Polychromatic418967fa.accept_16_4_15_12_1_1745 4 111
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 111 252 3 1 37 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 111 252
  (Polychromatic418967fa.accept_11_2_1_10_1_196 2 111 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 111 252 (Polychromatic418967fa.accept_19_1_16_5_1_5671 1 111 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 111
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 110 252 (allA_succ_of_accept 109 110 252 (accept_3_4 109 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 110 252 2 54 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 110 252 (Polychromatic418967fa.accept_13_3_6_5_1_2336 107 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 110 252 2 53 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 110 252
  (Polychromatic418967fa.accept_13_1_6_5_1_1610 105 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 110 252 2 52 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 110 252 (accept_3_4 103 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 110 252 2 51 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 110 252 (Polychromatic418967fa.accept_13_10_6_5_1_2297 101 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 110 252 2 50 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 110 252
  (Polychromatic418967fa.accept_15_9_5_12_1_1640 99 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 110 252 2 49 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 110 252 (accept_3_4 97 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 110 252 2 48 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 110 252 (Polychromatic418967fa.accept_13_4_6_5_1_2333 95 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 110 252 2 47 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 110 252
  (Polychromatic418967fa.accept_19_17_15_5_1_7096 93 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 92 110 252 2 46 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 91 110 252 (accept_3_4 91 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 110 252 2 45 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 110 252 (Polychromatic418967fa.accept_13_11_6_5_1_2339 89 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 110 252 2 44 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 110 252
  (Polychromatic418967fa.accept_19_11_15_5_1_5699 87 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 86 110 252 2 43 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 85 110 252 (accept_3_4 85 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 110 252 2 42 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 110 252 (Polychromatic418967fa.accept_15_8_5_12_1_4453 83 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 110 252 2 41 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 110 252
  (Polychromatic418967fa.accept_13_3_6_5_1_2336 81 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 110 252 2 40 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 110 252 (accept_3_4 79 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 110 252 2 39 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 110 252 (Polychromatic418967fa.accept_13_12_6_5_1_2335 77 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 110 252 2 38 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 110 252
  (Polychromatic418967fa.accept_13_10_6_5_1_2297 75 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 110 252 2 37 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 110 252 (accept_3_4 73 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 110 252 2 36 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 110 252 (Polychromatic418967fa.accept_27_17_2_9_1_5565 71 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 110 252 2 35 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 110 252
  (Polychromatic418967fa.accept_13_4_6_5_1_2333 69 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 110 252 2 34 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 110 252 (accept_3_4 67 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 110 252 2 33 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 110 252 (Polychromatic418967fa.accept_20_5_10_12_1_8200 65 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 110 252 2 32 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 110 252
  (Polychromatic418967fa.accept_13_11_6_5_1_2339 63 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 110 252 2 31 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 110 252 (accept_3_4 61 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 110 252 2 30 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 110 252 (Polychromatic418967fa.accept_27_5_2_9_1_9650 59 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 110 252 2 29 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 110 252
  (Polychromatic418967fa.accept_17_6_8_14_1_6706 57 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 110 252 2 28 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 110 252 (accept_3_4 55 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 110 252 2 27 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 110 252 (Polychromatic418967fa.accept_13_1_6_5_1_1610 53 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 110 252 2 26 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 110 252
  (Polychromatic418967fa.accept_13_12_6_5_1_2335 51 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 110 252 2 25 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 110 252 (accept_3_4 49 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 110 252 2 24 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 110 252 (Polychromatic418967fa.accept_15_2_5_12_1_369 47 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 110 252 2 23 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 110 252
  (Polychromatic418967fa.accept_17_11_8_14_1_8084 45 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 44 110 252 2 22 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 43 110 252 (accept_3_4 43 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 110 252 2 21 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 110 252 (Polychromatic418967fa.accept_17_7_8_14_1_6720 41 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 110 252 2 20 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 110 252
  (Polychromatic418967fa.accept_15_9_5_12_1_1640 39 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 110 252 2 19 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 110 252 (accept_3_4 37 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 110 252 2 18 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 110 252 (Polychromatic418967fa.accept_20_15_10_12_1_13874 35 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 110 252 2 17 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 110 252
  (Polychromatic418967fa.accept_17_16_8_14_1_6757 33 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 32 110 252 2 16 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 31 110 252 (accept_3_4 31 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 110 252 2 15 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 110 252 (Polychromatic418967fa.accept_13_3_6_5_1_2336 29 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 110 252 2 14 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 110 252
  (Polychromatic418967fa.accept_13_1_6_5_1_1610 27 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 110 252 2 13 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 110 252 (accept_3_4 25 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 110 252 2 12 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 110 252 (Polychromatic418967fa.accept_13_10_6_5_1_2297 23 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 110 252 2 11 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 110 252
  (Polychromatic418967fa.accept_15_6_5_12_1_1642 21 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 110 252 2 10 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 110 252 (accept_3_4 19 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 110 252 2 9 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 110 252 (Polychromatic418967fa.accept_13_4_6_5_1_2333 17 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 110 252 2 8 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 110 252
  (Polychromatic418967fa.accept_20_15_10_12_1_13874 15 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 14 110 252 2 7 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 13 110 252 (accept_3_4 13 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 110 252 2 6 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 110 252 (Polychromatic418967fa.accept_13_11_6_5_1_2339 11 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 110 252 2 5 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 110 252
  (Polychromatic418967fa.accept_15_9_5_12_1_1640 9 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 110 252 2 4 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 110 252 (accept_3_4 7 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 110
  252 2 3 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  110 252 (Polychromatic418967fa.accept_20_5_10_12_1_8200 5 110 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 110 252 2 2 55 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 110 252 (Polychromatic418967fa.accept_13_3_6_5_1_2336 3 110 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 110 252 2 1 55 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 110 252 (accept_3_4 1 110 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 110
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 109 252 (allA_succ_of_accept 108 109 252 (Polychromatic418967fa.accept_17_6_7_14_1_6704 108 109 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 109 252 (accept_3_5 107 109 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 109 252
  (Polychromatic418967fa.accept_15_1_4_12_1_2401 106 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 109 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 105 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 109 252 (accept_3_5 104 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 109 252 (Polychromatic418967fa.accept_19_8_14_5_1_9919 103
  109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 109 252
  (Polychromatic418967fa.accept_20_2_9_12_1_2546 102 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 109 252 (accept_3_5 101 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 109 252 (Polychromatic418967fa.accept_16_4_13_12_1_1740 100 109 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 109 252
  (Polychromatic418967fa.accept_15_9_4_12_1_1611 99 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 109 252 (accept_3_5 98 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 109 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 97 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 109 252 (Polychromatic418967fa.accept_25_21_9_2_1_15191 96 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 109 252 (accept_3_5 95 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 109 252 (Polychromatic418967fa.accept_22_6_21_10_1_12180 94
  109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 109 252
  (Polychromatic418967fa.accept_17_8_7_14_1_11730 93 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 109 252 (accept_3_5 92 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 109 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 91 109 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 109 252 (Polychromatic418967fa.accept_16_10_13_12_1_4873 90
  109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 109 252 (accept_3_5 89
  109 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 109 252
  (Polychromatic418967fa.accept_16_8_13_12_1_3809 88 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 109 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887 87 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 109 252 (accept_3_5 86 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 109 252 (Polychromatic418967fa.accept_19_9_14_5_1_1890 85 109
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 109 252
  (Polychromatic418967fa.accept_15_9_4_12_1_1611 84 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 109 252 (accept_3_5 83 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 109 252 (Polychromatic418967fa.accept_15_7_4_12_1_2530 82 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 109 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 81 109 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 109 252 (accept_3_5 80 109 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 109 252 (Polychromatic418967fa.accept_16_15_13_12_1_1787 79 109 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 109 252
  (Polychromatic418967fa.accept_17_10_7_14_1_4244 78 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 109 252 (accept_3_5 77 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 109 252 (Polychromatic418967fa.accept_15_1_4_12_1_2401 76 109 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 109 252 (Polychromatic418967fa.accept_22_9_21_10_1_15292 75
  109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 109 252 (accept_3_5 74
  109 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 109 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 73 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 109 252 (Polychromatic418967fa.accept_16_8_13_12_1_3809 72 109 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 109 252 (accept_3_5 71 109 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 109 252 (Polychromatic418967fa.accept_19_13_14_5_1_8545 70 109 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 109 252
  (Polychromatic418967fa.accept_15_9_4_12_1_1611 69 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 109 252 (accept_3_5 68 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 109 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887 67 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 109 252 (Polychromatic418967fa.accept_19_9_14_5_1_1890 66 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 109 252 (accept_3_5 65 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 109 252 (Polychromatic418967fa.accept_22_20_21_10_1_13754 64
  109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 109 252
  (Polychromatic418967fa.accept_16_15_13_12_1_1787 63 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 109 252 (accept_3_5 62 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 109 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 61 109 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 109 252 (Polychromatic418967fa.accept_19_3_14_5_1_8597 60 109
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 109 252 (accept_3_5 59 109
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 109 252
  (Polychromatic418967fa.accept_16_10_13_12_1_4873 58 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 109 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 57 109 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 109 252 (accept_3_5 56 109 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 109 252 (Polychromatic418967fa.accept_17_4_7_14_1_10583 55 109 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 109 252
  (Polychromatic418967fa.accept_15_9_4_12_1_1611 54 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 109 252 (accept_3_5 53 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 109 252 (Polychromatic418967fa.accept_15_7_4_12_1_2530 52 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 109 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 51 109 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 109 252 (accept_3_5 50 109 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 109 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 49 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 109 252
  (Polychromatic418967fa.accept_19_10_14_5_1_3079 48 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 109 252 (accept_3_5 47 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 109 252 (Polychromatic418967fa.accept_15_1_4_12_1_2401 46 109 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 109 252 (Polychromatic418967fa.accept_25_20_9_2_1_13537 45 109
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 109 252 (accept_3_5 44 109
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 109 252
  (Polychromatic418967fa.accept_20_3_9_12_1_6671 43 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 109 252 (Polychromatic418967fa.accept_16_10_13_12_1_4873 42 109 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 109 252 (accept_3_5 41 109 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 109 252 (Polychromatic418967fa.accept_16_8_13_12_1_3809 40 109 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 109 252
  (Polychromatic418967fa.accept_15_9_4_12_1_1611 39 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 109 252 (accept_3_5 38 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 109 252 (Polychromatic418967fa.accept_10_7_9_2_1_1887 37 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 109 252 (Polychromatic418967fa.accept_16_4_13_12_1_1740 36 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 109 252 (accept_3_5 35 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 109 252 (Polychromatic418967fa.accept_45_34_19_27_1_15291 34
  109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 109 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 33 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 109 252 (accept_3_5 32 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 109 252 (Polychromatic418967fa.accept_10_1_9_2_1_45 31 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 109 252 (Polychromatic418967fa.accept_19_11_14_5_1_5629 30 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 109 252 (accept_3_5 29 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 109 252 (Polychromatic418967fa.accept_19_9_14_5_1_1890 28 109
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 109 252
  (Polychromatic418967fa.accept_10_7_9_2_1_1887 27 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 109 252 (accept_3_5 26 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 109 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 25 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 109 252 (Polychromatic418967fa.accept_15_9_4_12_1_1611 24 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 109 252 (accept_3_5 23 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 109 252 (Polychromatic418967fa.accept_15_7_4_12_1_2530 22 109
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 109 252
  (Polychromatic418967fa.accept_10_1_9_2_1_45 21 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 109 252 (accept_3_5 20 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 109 252 (Polychromatic418967fa.accept_20_19_9_12_1_9740 19 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 109 252 (Polychromatic418967fa.accept_22_18_21_10_1_9100 18 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 109 252 (accept_3_5 17 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 109 252 (Polychromatic418967fa.accept_15_1_4_12_1_2401 16 109
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 109 252
  (Polychromatic418967fa.accept_16_15_13_12_1_1787 15 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 109 252 (accept_3_5 14 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 109 252 (Polychromatic418967fa.accept_19_13_14_5_1_8545 13 109 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 109 252
  (Polychromatic418967fa.accept_23_12_17_22_1_15290 12 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 109 252 (accept_3_5 11 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 109 252 (Polychromatic418967fa.accept_16_10_13_12_1_4873 10 109 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 109 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 9
  109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 109 252 (accept_3_5 8 109
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 109 252
  (Polychromatic418967fa.accept_10_7_9_2_1_1887 7 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 109 252 (Polychromatic418967fa.accept_17_6_7_14_1_6704 6 109 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 109 252 (accept_3_5 5 109 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 109 252 (Polychromatic418967fa.accept_16_4_13_12_1_1740 4 109 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 109 252
  (Polychromatic418967fa.accept_19_3_14_5_1_8597 3 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 109 252 (accept_3_5 2 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  109 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 1 109 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 109
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 108 252 (allA_succ_of_accept 107 108 252 (Polychromatic418967fa.accept_11_8_9_10_1_503 107 108 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 108 252 2 53 54 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 105 108 252 3 35 36 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 104 108 252 4 26 27 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 108 252
  (Polychromatic418967fa.accept_13_12_4_5_1_1637 103 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 108 252 6 17 18 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 108 252 (Polychromatic418967fa.accept_13_10_4_5_1_2331 101 108 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 108 252 4 25 27 63 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 99 108 252 9 11 12 28
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 98 108 252 2 49 54
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 108 252
  (Polychromatic418967fa.accept_13_6_4_5_1_2330 97 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 108 252 12 8 9 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 95 108 252 (Polychromatic418967fa.accept_10_5_8_2_1_517 95 108 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 108 252 2 47 54 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 93 108 252 3 31 36 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 92 108 252 4 23 27 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 108 252
  (Polychromatic418967fa.accept_22_3_20_10_1_12189 91 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 90 108 252 18 5 6 14 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 89 108 252 (Polychromatic418967fa.accept_11_1_9_10_1_184 89 108 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 108 252 4 22 27 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 108 252 3 29 36 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 108 252 2 43 54 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 108 252
  (Polychromatic418967fa.accept_10_5_8_2_1_517 85 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 108 252 12 7 9 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 83 108 252 (Polychromatic418967fa.accept_15_8_3_12_1_1657 83 108 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 108 252 2 41 54 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 108 252 9 9 12 28 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 108 252 4 20 27 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 108 252
  (Polychromatic418967fa.accept_13_1_4_5_1_113 79 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 108 252 6 13 18 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 108 252 (Polychromatic418967fa.accept_13_12_4_5_1_1637 77 108 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 108 252 4 19 27 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 108 252 3 25 36 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 108 252 2 37 54 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 108 252
  (Polychromatic418967fa.accept_15_13_3_12_1_1609 73 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 72 108 252 36 2 3 7 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 108 252 (Polychromatic418967fa.accept_13_6_4_5_1_2330 71 108 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 108 252 2 35 54 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 108 252 3 23 36 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 108 252 4 17 27 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 108 252
  (Polychromatic418967fa.accept_11_1_9_10_1_184 67 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 108 252 6 11 18 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 108 252 (Polychromatic418967fa.accept_10_5_8_2_1_517 65 108 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 108 252 4 16 27 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 108 252 9 7 12 28 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 108 252 2 31 54 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 108 252
  (Polychromatic418967fa.accept_13_9_4_5_1_1651 61 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 108 252 12 5 9 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 108 252 (Polychromatic418967fa.accept_17_8_6_14_1_6718 59 108 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 108 252 2 29 54 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 108 252 3 19 36 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 108 252 4 14 27 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 108 252
  (Polychromatic418967fa.accept_10_5_8_2_1_517 55 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 108 252 18 3 6 14 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 108 252 (Polychromatic418967fa.accept_13_1_4_5_1_113 53 108 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 108 252 4 13 27 63 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 108 252 3 17 36 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 108 252 2 25 54 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 108 252
  (Polychromatic418967fa.accept_13_10_4_5_1_2331 49 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 108 252 12 4 9 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 108 252 (Polychromatic418967fa.accept_15_2_3_12_1_891 47 108 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 108 252 2 23 54 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 108 252 9 5 12 28 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 108 252 4 11 27 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 108 252
  (Polychromatic418967fa.accept_15_13_3_12_1_1609 43 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 42 108 252 6 7 18 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 41 108 252 (Polychromatic418967fa.accept_11_8_9_10_1_503 41 108 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 108 252 4 10 27 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 108 252 3 13 36 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 108 252 2 19 54 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 108 252
  (Polychromatic418967fa.accept_15_7_3_12_1_365 37 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 108 252 36 1 3 7 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 108 252 (Polychromatic418967fa.accept_10_5_8_2_1_517 35 108 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 108 252 2 17 54 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 108 252 3 11 36 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 108 252 4 8 27 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 108 252
  (Polychromatic418967fa.accept_19_12_13_5_1_11331 31 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 30 108 252 6 5 18 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 108 252 (Polychromatic418967fa.accept_19_10_13_5_1_3091 29 108 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 108 252 4 7 27 63 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 108 252 9 3 12 28 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 108 252 2 13 54 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 108 252
  (Polychromatic418967fa.accept_10_5_8_2_1_517 25 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 108 252 12 2 9 21 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 108 252 (Polychromatic418967fa.accept_11_1_9_10_1_184 23 108 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 108 252 2 11 54 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 108 252 3 7 36 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 108 252 4 5 27 63 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 108 252 (Polychromatic418967fa.accept_11_8_9_10_1_503
  19 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 108 252 18 1 6 14
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 108 252
  (Polychromatic418967fa.accept_15_2_3_12_1_891 17 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 108 252 4 4 27 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 15 108 252 3 5 36 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 14 108 252 2 7 54 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 108 252 (Polychromatic418967fa.accept_15_13_3_12_1_1609 13 108 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 108 252 12 1 9 21 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 108 252
  (Polychromatic418967fa.accept_19_11_13_5_1_5714 11 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 10 108 252 2 5 54 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 9 108 252 9 1 12 28 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 8 108 252 4 2 27 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 7 108 252 (Polychromatic418967fa.accept_15_7_3_12_1_365 7 108 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 108 252 6 1 18 42 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 108 252
  (Polychromatic418967fa.accept_10_5_8_2_1_517 5 108 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 4 108 252 4 1 27 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 3 108 252 3 1 36 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 2 108 252 2 1 54 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 108 252 (Polychromatic418967fa.accept_11_1_9_10_1_184 1 108 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 108
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 107 252 (allA_succ_of_accept 106 107 252 (accept_3_4 106 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 105 107 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 105 107 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 107 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 104 107
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 107 252 (accept_3_4 103 107
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 107 252
  (Polychromatic418967fa.accept_13_11_3_5_1_982 102 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 107 252 (Polychromatic418967fa.accept_22_13_19_10_1_15251 101 107 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 107 252 (accept_3_4 100 107 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 99 107 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 99 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 107 252
  (Polychromatic418967fa.accept_25_23_7_2_1_15289 98 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 97 107 252 (accept_3_4 97 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 96 107 252 (Polychromatic418967fa.accept_15_6_2_12_1_885 96 107 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 107 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 95 107 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 107 252 (accept_3_4 94 107 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 107 252 (Polychromatic418967fa.accept_13_2_3_5_1_2294
  93 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 107 252
  (Polychromatic418967fa.accept_13_1_3_5_1_140 92 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 107 252 (accept_3_4 91 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 107 252 (Polychromatic418967fa.accept_16_10_11_12_1_4835 90 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 89 107 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 89 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 107 252 (accept_3_4 88 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 107 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 87 107 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 107 252
  (Polychromatic418967fa.accept_11_9_8_10_1_934 86 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 107 252 (accept_3_4 85 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 107 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 84 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 107 252 (Polychromatic418967fa.accept_19_7_12_5_1_7123 83 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 107 252 (accept_3_4 82 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 107 252 (Polychromatic418967fa.accept_15_6_2_12_1_885 81 107
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 107 252
  (Polychromatic418967fa.accept_13_2_3_5_1_2294 80 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 107 252 (accept_3_4 79 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 107 252 (Polychromatic418967fa.accept_15_3_2_12_1_2469 78 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 107 252 (Polychromatic418967fa.accept_17_9_5_14_1_4277 77 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 107 252 (accept_3_4 76 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 107 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 75 107
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 107 252
  (Polychromatic418967fa.accept_10_4_7_2_1_211 74 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 107 252 (accept_3_4 73 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 107 252 (Polychromatic418967fa.accept_16_8_11_12_1_962 72 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 107 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 71 107 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 107 252 (accept_3_4 70 107 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 107 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 69 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 107 252
  (Polychromatic418967fa.accept_16_4_11_12_1_1775 68 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 107 252 (accept_3_4 67 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 107 252 (Polychromatic418967fa.accept_13_1_3_5_1_140 66 107 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 107 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 65 107
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 107 252 (accept_3_4 64 107
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 107 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 63 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 107 252 (Polychromatic418967fa.accept_20_2_7_12_1_5215 62 107 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 107 252 (accept_3_4 61 107 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 107 252 (Polychromatic418967fa.accept_13_8_3_5_1_1636 60 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 107 252
  (Polychromatic418967fa.accept_10_9_7_2_1_887 59 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 107 252 (accept_3_4 58 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 107 252 (Polychromatic418967fa.accept_20_17_7_12_1_6632 57 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 107 252 (Polychromatic418967fa.accept_16_8_11_12_1_962 56 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 107 252 (accept_3_4 55 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 107 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 54 107
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 107 252
  (Polychromatic418967fa.accept_11_9_8_10_1_934 53 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 107 252 (accept_3_4 52 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 107 252 (Polychromatic418967fa.accept_15_6_2_12_1_885 51 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 107 252 (Polychromatic418967fa.accept_13_11_3_5_1_982 50 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 107 252 (accept_3_4 49 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 107 252 (Polychromatic418967fa.accept_13_9_3_5_1_1605 48 107
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 107 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 47 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 107 252 (accept_3_4 46 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 107 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 45 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 107 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 44 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 107 252 (accept_3_4 43 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 107 252 (Polychromatic418967fa.accept_11_9_8_10_1_934 42 107
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 107 252
  (Polychromatic418967fa.accept_13_2_3_5_1_2294 41 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 107 252 (accept_3_4 40 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 107 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 39 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 107 252 (Polychromatic418967fa.accept_25_13_7_2_1_15247 38 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 107 252 (accept_3_4 37 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 107 252 (Polychromatic418967fa.accept_15_6_2_12_1_885 36 107
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 107 252
  (Polychromatic418967fa.accept_10_5_7_2_1_516 35 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 107 252 (accept_3_4 34 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 107 252 (Polychromatic418967fa.accept_15_3_2_12_1_2469 33 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 107 252 (Polychromatic418967fa.accept_13_6_3_5_1_3167 32 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 107 252 (accept_3_4 31 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 107 252 (Polychromatic418967fa.accept_19_11_12_5_1_7124 30 107
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 107 252
  (Polychromatic418967fa.accept_10_9_7_2_1_887 29 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 107 252 (accept_3_4 28 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 107 252 (Polychromatic418967fa.accept_13_1_3_5_1_140 27 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 107 252 (Polychromatic418967fa.accept_16_10_11_12_1_4835 26 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 107 252 (accept_3_4 25 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 107 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 24 107
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 107 252
  (Polychromatic418967fa.accept_8_7_3_4_1_404 23 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 107 252 (accept_3_4 22 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 107 252 (Polychromatic418967fa.accept_13_8_3_5_1_1636 21 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 107 252 (Polychromatic418967fa.accept_11_9_8_10_1_934 20 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 107 252 (accept_3_4 19 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 107 252 (Polychromatic418967fa.accept_15_3_2_12_1_2469 18 107
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 107 252
  (Polychromatic418967fa.accept_16_1_11_12_1_1774 17 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 107 252 (accept_3_4 16 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 107 252 (Polychromatic418967fa.accept_8_7_3_4_1_404 15 107 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 107 252 (Polychromatic418967fa.accept_10_4_7_2_1_211 14 107
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 107 252 (accept_3_4 13 107
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 107 252
  (Polychromatic418967fa.accept_25_12_7_2_1_15288 12 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 107 252 (Polychromatic418967fa.accept_13_11_3_5_1_982 11 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 107 252 (accept_3_4 10 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 107 252 (Polychromatic418967fa.accept_10_9_7_2_1_887 9 107 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 107 252
  (Polychromatic418967fa.accept_13_8_3_5_1_1636 8 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 107 252 (accept_3_4 7 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  107 252 (Polychromatic418967fa.accept_13_6_3_5_1_3167 6 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 107 252 (Polychromatic418967fa.accept_10_5_7_2_1_516 5 107 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 107 252 (accept_3_4 4 107 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 107 252 (Polychromatic418967fa.accept_15_3_2_12_1_2469 3 107 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 107 252
  (Polychromatic418967fa.accept_13_2_3_5_1_2294 2 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 107 252 (accept_3_4 1 107 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 107
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 106 252 (allA_succ_of_accept 105 106 252 (Polychromatic418967fa.accept_19_10_11_5_1_7093 105 106 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 106 252 2 52 53 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 106 252
  (Polychromatic418967fa.accept_13_12_2_5_1_1634 103 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 106 252 2 51 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 106 252 (accept_3_5 101 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 106 252 2 50 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 106 252 (Polychromatic418967fa.accept_16_3_10_12_1_4814 99 106 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 106 252 2 49 53 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 106 252
  (Polychromatic418967fa.accept_20_17_6_12_1_8185 97 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 96 106 252 2 48 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 95 106 252 (accept_3_5 95 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 106 252 2 47 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 106 252 (Polychromatic418967fa.accept_16_13_10_12_1_1811 93 106 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 106 252 2 46 53 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 106 252
  (Polychromatic418967fa.accept_10_1_6_2_1_867 91 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 106 252 2 45 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 106 252 (accept_3_5 89 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 106 252 2 44 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 106 252 (Polychromatic418967fa.accept_13_9_2_5_1_2310 87 106 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 106 252 2 43 53 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 106 252
  (Polychromatic418967fa.accept_13_7_2_5_1_2344 85 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 106 252 2 42 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 106 252 (accept_3_5 83 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 106 252 2 41 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 106 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 81 106 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 106 252 2 40 53 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 106 252
  (Polychromatic418967fa.accept_15_4_1_12_1_914 79 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 106 252 2 39 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 106 252 (accept_3_5 77 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 106 252 2 38 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 106 252 (Polychromatic418967fa.accept_13_10_2_5_1_1633 75 106 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 106 252 2 37 53 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 106 252
  (Polychromatic418967fa.accept_15_13_1_12_1_1638 73 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 72 106 252 2 36 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 71 106 252 (accept_3_5 71 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 106 252 2 35 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 106 252 (Polychromatic418967fa.accept_11_3_7_10_1_180 69 106 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 106 252 2 34 53 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 106 252
  (Polychromatic418967fa.accept_16_3_10_12_1_4814 67 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 66 106 252 2 33 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 65 106 252 (accept_3_5 65 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 106 252 2 32 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 106 252 (Polychromatic418967fa.accept_19_6_11_5_1_5628 63 106 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 106 252 2 31 53 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 106 252
  (Polychromatic418967fa.accept_10_1_6_2_1_867 61 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 106 252 2 30 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 106 252 (accept_3_5 59 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 106 252 2 29 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 106 252 (Polychromatic418967fa.accept_20_17_6_12_1_8185 57 106 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 106 252 2 28 53 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 106 252
  (Polychromatic418967fa.accept_13_3_2_5_1_1632 55 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 106 252 2 27 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 106 252 (accept_3_5 53 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 106 252 2 26 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 106 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 51 106 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 106 252 2 25 53 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 106 252
  (Polychromatic418967fa.accept_13_10_2_5_1_1633 49 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 106 252 2 24 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 106 252 (accept_3_5 47 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 106 252 2 23 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 106 252 (Polychromatic418967fa.accept_16_13_10_12_1_1811 45 106 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 106 252 2 22 53 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 106 252
  (Polychromatic418967fa.accept_13_4_2_5_1_4045 43 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 106 252 2 21 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 106 252 (accept_3_5 41 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 106 252 2 20 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 106 252 (Polychromatic418967fa.accept_22_17_18_10_1_5783 39 106 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 106 252 2 19 53 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 106 252
  (Polychromatic418967fa.accept_16_5_10_12_1_4904 37 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 36 106 252 2 18 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 35 106 252 (accept_3_5 35 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 106 252 2 17 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 106 252 (Polychromatic418967fa.accept_13_7_2_5_1_2344 33 106 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 106 252 2 16 53 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 106 252
  (Polychromatic418967fa.accept_10_1_6_2_1_867 31 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 106 252 2 15 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 106 252 (accept_3_5 29 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 106 252 2 14 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 27 106 252 (Polychromatic418967fa.accept_16_11_10_12_1_4832 27 106 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 106 252 2 13 53 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 106 252
  (Polychromatic418967fa.accept_11_3_7_10_1_180 25 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 106 252 2 12 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 106 252 (accept_3_5 23 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 106 252 2 11 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 106 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 21 106 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 106 252 2 10 53 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 106 252
  (Polychromatic418967fa.accept_15_4_1_12_1_914 19 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 106 252 2 9 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 106 252 (accept_3_5 17 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 106 252 2 8 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 15 106 252 (Polychromatic418967fa.accept_19_15_11_5_1_5713 15 106 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 106 252 2 7 53 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 106 252
  (Polychromatic418967fa.accept_15_13_1_12_1_1638 13 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 106 252 2 6 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 106 252 (accept_3_5 11 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 106 252 2 5 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 106 252 (Polychromatic418967fa.accept_13_9_2_5_1_2310 9 106 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 106 252 2 4 53 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 106 252
  (Polychromatic418967fa.accept_13_7_2_5_1_2344 7 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 106 252 2 3 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 106 252 (accept_3_5 5 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 106
  252 2 2 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3
  106 252 (Polychromatic418967fa.accept_11_3_7_10_1_180 3 106 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 2 106 252 2 1 53 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 1 106 252 (Polychromatic418967fa.accept_10_1_6_2_1_867 1 106 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 106
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 105 252 (allA_succ_of_accept 104 105 252 (Polychromatic418967fa.accept_11_5_6_10_1_1432 104 105 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 105 252
  (Polychromatic418967fa.accept_10_3_5_2_1_38 103 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 105 252 3 34 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 105 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 101 105 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 105 252
  (Polychromatic418967fa.accept_13_9_1_5_1_964 100 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 99 105 252 3 33 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 98 105 252 7 14 15 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 97 105 252 (Polychromatic418967fa.accept_10_7_5_2_1_880 97 105 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 105 252 3 32 35 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 105 252
  (Polychromatic418967fa.accept_13_4_1_5_1_1628 95 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 105 252 (Polychromatic418967fa.accept_13_3_1_5_1_499 94 105 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 105 252 3 31 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 105 252
  (Polychromatic418967fa.accept_19_16_10_5_1_7106 92 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 91 105 252 7 13 15 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 90 105 252 3 30 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 105 252 (Polychromatic418967fa.accept_19_13_10_5_1_11329 89 105
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 105 252
  (Polychromatic418967fa.accept_10_8_5_2_1_881 88 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 105 252 3 29 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 105 252 (Polychromatic418967fa.accept_13_8_1_5_1_3176 86 105 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 105 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 85 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 105 252 21 4 5 12 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 83 105 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 83 105 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 105 252 (Polychromatic418967fa.accept_11_5_6_10_1_1432 82 105
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 105 252 3 27 35 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 105 252
  (Polychromatic418967fa.accept_26_2_1_18_1_11702 80 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 105 252 (Polychromatic418967fa.accept_17_11_3_14_1_6736 79 105 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 105 252 3 26 35 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 77 105 252 7 11 15 36 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 76 105 252
  (Polychromatic418967fa.accept_27_22_24_9_1_15287 76 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 75 105 252 3 25 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 74 105 252 (Polychromatic418967fa.accept_13_9_1_5_1_964 74 105 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 105 252
  (Polychromatic418967fa.accept_10_3_5_2_1_38 73 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 105 252 3 24 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 105 252 (Polychromatic418967fa.accept_11_5_6_10_1_1432 71 105 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 105 252 7 10 15 36 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 105 252 3 23 35 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 105 252
  (Polychromatic418967fa.accept_10_8_5_2_1_881 68 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 105 252 (Polychromatic418967fa.accept_10_7_5_2_1_880 67 105 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 105 252 3 22 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 105 252 (Polychromatic418967fa.accept_19_8_10_5_1_9903
  65 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 105 252
  (Polychromatic418967fa.accept_13_12_1_5_1_1650 64 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 105 252 21 3 5 12 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 105 252 (Polychromatic418967fa.accept_17_11_3_14_1_6736 62 105 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 105 252 (Polychromatic418967fa.accept_8_5_1_4_1_628
  61 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 105 252 3 20 35 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 105 252
  (Polychromatic418967fa.accept_19_2_10_5_1_5639 59 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 105 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 58 105 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 105 252 3 19 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 105 252 7 8 15 36 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 105 252 (Polychromatic418967fa.accept_13_3_1_5_1_499
  55 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 105 252 3 18 35 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 105 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 53 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 105 252 (Polychromatic418967fa.accept_16_4_9_12_1_4829 52 105 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 105 252 3 17 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 105 252 (Polychromatic418967fa.accept_16_2_9_12_1_46
  50 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 49 105 252 7 7 15 36
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 48 105 252 3 16 35
  84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 105 252
  (Polychromatic418967fa.accept_10_7_5_2_1_880 47 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 105 252 (Polychromatic418967fa.accept_19_8_10_5_1_9903 46 105 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 105 252 3 15 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 105 252
  (Polychromatic418967fa.accept_27_17_24_9_1_15286 44 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 105 252 (Polychromatic418967fa.accept_10_3_5_2_1_38 43 105 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 105 252 21 2 5 12 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 105 252
  (Polychromatic418967fa.accept_19_3_10_5_1_4314 41 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 105 252 (Polychromatic418967fa.accept_16_8_9_12_1_1737 40 105 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 105 252 3 13 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 105 252 (Polychromatic418967fa.accept_10_8_5_2_1_881
  38 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 105 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 37 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 105 252 3 12 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 35 105 252 7 5 15 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 34 105 252 (Polychromatic418967fa.accept_13_8_1_5_1_3176 34 105 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 105 252 3 11 35 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 105 252
  (Polychromatic418967fa.accept_13_6_1_5_1_3988 32 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 105 252 (Polychromatic418967fa.accept_23_8_13_22_1_13677 31 105 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 105 252 3 10 35 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 105 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 29 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 105 252 7 4 15 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 27 105 252 3 9 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 105 252 (Polychromatic418967fa.accept_19_7_10_5_1_3090 26 105 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 105 252 (Polychromatic418967fa.accept_13_12_1_5_1_1650 25 105
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 105 252 3 8 35 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 105 252
  (Polychromatic418967fa.accept_10_3_5_2_1_38 23 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 105 252 (Polychromatic418967fa.accept_13_9_1_5_1_964 22 105 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 105 252 21 1 5 12 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 105 252 (Polychromatic418967fa.accept_16_4_9_12_1_4829
  20 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 105 252
  (Polychromatic418967fa.accept_13_6_1_5_1_3988 19 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 105 252 3 6 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 105 252 (Polychromatic418967fa.accept_10_7_5_2_1_880 17 105 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 105 252 (Polychromatic418967fa.accept_11_5_6_10_1_1432 16 105
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 105 252 3 5 35 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 105 252 7 2 15 36 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 105 252
  (Polychromatic418967fa.accept_8_5_1_4_1_628 13 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 105 252 3 4 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 105 252 (Polychromatic418967fa.accept_17_11_3_14_1_6736 11 105 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 105 252
  (Polychromatic418967fa.accept_20_10_5_12_1_13866 10 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 9 105 252 3 3 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 8 105 252 (Polychromatic418967fa.accept_10_8_5_2_1_881 8 105 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 7 105 252 7 1 15 36 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 6 105 252 3 2 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 105 252 (Polychromatic418967fa.accept_8_5_1_4_1_628 5
  105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 105 252
  (Polychromatic418967fa.accept_13_4_1_5_1_1628 4 105 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 105 252 3 1 35 84 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 105 252 (Polychromatic418967fa.accept_16_2_9_12_1_46 2 105 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 105 252 (Polychromatic418967fa.accept_27_1_24_9_1_15285 1 105
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 105
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 104 252 (allA_succ_of_accept 103 104 252 (accept_3_4 103 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 104 252 2 51 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 104 252 (Polychromatic418967fa.accept_15_11_14_12_1_2458 101 104 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 104 252 4 25 26 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 104 252
  (Polychromatic418967fa.accept_15_9_14_12_1_913 99 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 104 252 2 49 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 104 252 (accept_3_4 97 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 104 252 4 24 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 104 252 (Polychromatic418967fa.accept_16_15_8_12_1_2737 95 104 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 104 252 2 47 52 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 104 252
  (Polychromatic418967fa.accept_16_13_8_12_1_2723 93 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 92 104 252 4 23 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 91 104 252 (accept_3_4 91 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 104 252 2 45 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 104 252 (Polychromatic418967fa.accept_16_9_8_12_1_979 89 104 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 104 252 4 22 26 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 104 252
  (Polychromatic418967fa.accept_10_7_4_2_1_903 87 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 104 252 2 43 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 104 252 (accept_3_4 85 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 104 252 4 21 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 104 252 (Polychromatic418967fa.accept_11_6_5_10_1_2724 83 104 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 104 252 2 41 52 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 104 252
  (Polychromatic418967fa.accept_11_4_5_10_1_926 81 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 104 252 4 20 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 104 252 (accept_3_4 79 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 104 252 2 39 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 104 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 77 104 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 104 252 4 19 26 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 104 252
  (Polychromatic418967fa.accept_16_11_8_12_1_1767 75 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 74 104 252 2 37 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 73 104 252 (accept_3_4 73 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 104 252 4 18 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 104 252 (Polychromatic418967fa.accept_15_11_14_12_1_2458 71 104 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 104 252 2 35 52 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 104 252
  (Polychromatic418967fa.accept_15_9_14_12_1_913 69 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 104 252 4 17 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 104 252 (accept_3_4 67 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 104 252 2 33 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 104 252 (Polychromatic418967fa.accept_16_1_8_12_1_405 65 104 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 104 252 4 16 26 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 104 252
  (Polychromatic418967fa.accept_16_15_8_12_1_2737 63 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 62 104 252 2 31 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 61 104 252 (accept_3_4 61 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 104 252 4 15 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 104 252 (Polychromatic418967fa.accept_11_4_5_10_1_926 59 104 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 104 252 2 29 52 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 104 252
  (Polychromatic418967fa.accept_10_7_4_2_1_903 57 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 104 252 4 14 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 104 252 (accept_3_4 55 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 104 252 2 27 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 104 252 (Polychromatic418967fa.accept_16_5_8_12_1_1766 53 104 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 104 252 4 13 26 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 104 252
  (Polychromatic418967fa.accept_16_3_8_12_1_2736 51 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 104 252 2 25 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 104 252 (accept_3_4 49 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 104 252 4 12 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 104 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 47 104 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 104 252 2 23 52 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 104 252
  (Polychromatic418967fa.accept_16_13_8_12_1_2723 45 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 44 104 252 4 11 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 43 104 252 (accept_3_4 43 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 104 252 2 21 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 104 252 (Polychromatic418967fa.accept_15_11_14_12_1_2458 41 104 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 104 252 4 10 26 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 104 252
  (Polychromatic418967fa.accept_11_6_5_10_1_2724 39 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 104 252 2 19 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 104 252 (accept_3_4 37 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 104 252 4 9 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 104 252 (Polychromatic418967fa.accept_16_3_8_12_1_2736 35 104 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 104 252 2 17 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 104 252 (Polychromatic418967fa.accept_16_1_8_12_1_405
  33 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 104 252 4 8 26 63
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 104 252
  (accept_3_4 31 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 104 252 2 15 52 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 104 252
  (Polychromatic418967fa.accept_16_13_8_12_1_2723 29 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 28 104 252 4 7 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 27 104 252 (Polychromatic418967fa.accept_10_7_4_2_1_903 27 104 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 104 252 2 13 52 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 104 252 (accept_3_4 25 104 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 104 252 4 6 26 63 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 104 252
  (Polychromatic418967fa.accept_16_7_8_12_1_4902 23 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 104 252 2 11 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 104 252 (Polychromatic418967fa.accept_16_5_8_12_1_1766 21 104 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 104 252 4 5 26 63 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 104 252 (accept_3_4 19 104 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 104 252 2 9 52 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 104 252
  (Polychromatic418967fa.accept_10_7_4_2_1_903 17 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 104 252 4 4 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 15 104 252 (Polychromatic418967fa.accept_11_4_5_10_1_926 15 104 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 104 252 2 7 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 104 252 (accept_3_4 13 104 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 12 104 252 4 3 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 104 252 (Polychromatic418967fa.accept_15_11_14_12_1_2458 11 104
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 104 252 2 5 52 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 104 252
  (Polychromatic418967fa.accept_15_9_14_12_1_913 9 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 104 252 4 2 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 104 252 (accept_3_4 7 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 104
  252 2 3 52 126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  104 252 (Polychromatic418967fa.accept_16_5_8_12_1_1766 5 104 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 104 252 4 1 26 63 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 3 104 252 (Polychromatic418967fa.accept_16_3_8_12_1_2736 3 104 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 104 252 2 1 52 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 104 252 (accept_3_4 1 104 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 104
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  103 252 (allA_succ_of_accept 102 103 252 (Polychromatic418967fa.accept_22_14_15_10_1_12213 102 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 103 252 (accept_3_5 101 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 103 252 (Polychromatic418967fa.accept_15_10_13_12_1_3384 100
  103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 103 252
  (Polychromatic418967fa.accept_8_3_7_4_1_42 99 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 103 252 (accept_3_5 98 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 103 252 (Polychromatic418967fa.accept_13_6_12_5_1_2304 97 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 103 252 (Polychromatic418967fa.accept_27_15_22_9_1_15242 96 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 103 252 (accept_3_5 95 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 103 252 (Polychromatic418967fa.accept_22_6_15_10_1_10705 94
  103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 103 252
  (Polychromatic418967fa.accept_11_5_4_10_1_524 93 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 103 252 (accept_3_5 92 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 103 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 91 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 103 252 (Polychromatic418967fa.accept_19_14_8_5_1_8606 90 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 103 252 (accept_3_5 89 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 103 252 (Polychromatic418967fa.accept_16_8_7_12_1_7207 88 103
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 103 252
  (Polychromatic418967fa.accept_27_6_22_9_1_15284 87 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 103 252 (accept_3_5 86 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 103 252 (Polychromatic418967fa.accept_10_5_3_2_1_899 85 103 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 103 252 (Polychromatic418967fa.accept_13_6_12_5_1_2304 84 103
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 103 252 (accept_3_5 83 103
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 103 252
  (Polychromatic418967fa.accept_11_5_4_10_1_524 82 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 81 103 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 81 103 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 103 252 (accept_3_5 80 103 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 103 252 (Polychromatic418967fa.accept_13_1_12_5_1_1601 79 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 103 252
  (Polychromatic418967fa.accept_15_3_13_12_1_348 78 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 103 252 (accept_3_5 77 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 103 252 (Polychromatic418967fa.accept_15_1_13_12_1_347 76 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 103 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 75 103 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 103 252 (accept_3_5 74 103 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 103 252 (Polychromatic418967fa.accept_13_8_12_5_1_1604 73 103 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 103 252
  (Polychromatic418967fa.accept_13_7_12_5_1_1603 72 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 103 252 (accept_3_5 71 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 103 252 (Polychromatic418967fa.accept_15_10_13_12_1_3384 70 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 103 252 (Polychromatic418967fa.accept_13_4_12_5_1_476 69 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 103 252 (accept_3_5 68 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 103 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 67 103 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 103 252
  (Polychromatic418967fa.accept_13_1_12_5_1_1601 66 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 103 252 (accept_3_5 65 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 103 252 (Polychromatic418967fa.accept_17_13_1_14_1_1149 64 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 103 252 (Polychromatic418967fa.accept_15_3_13_12_1_348 63 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 103 252 (accept_3_5 62 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 103 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 61 103
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 103 252
  (Polychromatic418967fa.accept_11_5_4_10_1_524 60 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 103 252 (accept_3_5 59 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 103 252 (Polychromatic418967fa.accept_13_6_12_5_1_2304 58 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 103 252 (Polychromatic418967fa.accept_24_9_7_12_1_3227 57 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 103 252 (accept_3_5 56 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 103 252 (Polychromatic418967fa.accept_10_5_3_2_1_899 55 103
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 103 252
  (Polychromatic418967fa.accept_13_2_12_5_1_1602 54 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 103 252 (accept_3_5 53 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 103 252 (Polychromatic418967fa.accept_16_4_7_12_1_2734 52 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 103 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 51 103 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 103 252 (accept_3_5 50 103 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 103 252 (Polychromatic418967fa.accept_11_5_4_10_1_524 49 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 103 252
  (Polychromatic418967fa.accept_15_3_13_12_1_348 48 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 103 252 (accept_3_5 47 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 103 252 (Polychromatic418967fa.accept_13_7_12_5_1_1603 46 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 103 252 (Polychromatic418967fa.accept_10_5_3_2_1_899 45 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 103 252 (accept_3_5 44 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 103 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 43 103 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 103 252
  (Polychromatic418967fa.accept_19_4_8_5_1_5636 42 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 103 252 (accept_3_5 41 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 103 252 (Polychromatic418967fa.accept_13_1_12_5_1_1601 40 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 103 252 (Polychromatic418967fa.accept_22_17_15_10_1_15283 39 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 103 252 (accept_3_5 38 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 103 252 (Polychromatic418967fa.accept_16_5_7_12_1_7206 37 103
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 103 252
  (Polychromatic418967fa.accept_16_4_7_12_1_2734 36 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 103 252 (accept_3_5 35 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 103 252 (Polychromatic418967fa.accept_13_8_12_5_1_1604 34 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 103 252 (Polychromatic418967fa.accept_13_7_12_5_1_1603 33 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 103 252 (accept_3_5 32 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 103 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 31 103
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 103 252
  (Polychromatic418967fa.accept_13_4_12_5_1_476 30 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 103 252 (accept_3_5 29 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 103 252 (Polychromatic418967fa.accept_13_2_12_5_1_1602 28 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 103 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 27 103 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 103 252 (accept_3_5 26 103 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 103 252 (Polychromatic418967fa.accept_10_5_3_2_1_899 25 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 103 252
  (Polychromatic418967fa.accept_16_8_7_12_1_7207 24 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 103 252 (accept_3_5 23 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 103 252 (Polychromatic418967fa.accept_19_3_8_5_1_1875 22 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 103 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 21 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 103 252 (accept_3_5 20 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 103 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 19 103 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 103 252
  (Polychromatic418967fa.accept_15_3_13_12_1_348 18 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 103 252 (accept_3_5 17 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 103 252 (Polychromatic418967fa.accept_11_5_4_10_1_524 16 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 103 252 (Polychromatic418967fa.accept_10_5_3_2_1_899 15 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 103 252 (accept_3_5 14 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 103 252 (Polychromatic418967fa.accept_17_13_1_14_1_1149 13 103
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 103 252
  (Polychromatic418967fa.accept_19_12_8_5_1_8538 12 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 103 252 (accept_3_5 11 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 103 252 (Polychromatic418967fa.accept_15_10_13_12_1_3384 10 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 103 252 (Polychromatic418967fa.accept_20_9_3_12_1_6627 9 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 103 252 (accept_3_5 8 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 103 252 (Polychromatic418967fa.accept_13_7_12_5_1_1603 7 103
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 103 252
  (Polychromatic418967fa.accept_13_6_12_5_1_2304 6 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 103 252 (accept_3_5 5 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  103 252 (Polychromatic418967fa.accept_13_4_12_5_1_476 4 103 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 103 252 (Polychromatic418967fa.accept_8_3_7_4_1_42 3 103 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 103 252 (accept_3_5 2 103 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 103 252 (Polychromatic418967fa.accept_10_1_3_2_1_220 1 103 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 103
  252))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  102 252 (allA_succ_of_accept 101 102 252 (Polychromatic418967fa.accept_19_6_7_5_1_256 101 102 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 102 252 2 50 51 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 99 102 252 3 33 34 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 98 102 252 2 49 51 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 102 252
  (Polychromatic418967fa.accept_13_6_11_5_1_133 97 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 102 252 6 16 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 102 252 (Polychromatic418967fa.accept_11_7_3_10_1_1461 95 102 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 102 252 2 47 51 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 93 102 252 3 31 34 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 92 102 252 2 46 51 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 102 252
  (Polychromatic418967fa.accept_24_19_6_12_1_15282 91 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 90 102 252 6 15 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 89 102 252 (Polychromatic418967fa.accept_19_13_7_5_1_5712 89 102 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 102 252 2 44 51 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 102 252 3 29 34 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 102 252 2 43 51 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 102 252
  (Polychromatic418967fa.accept_13_7_11_5_1_2302 85 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 102 252 6 14 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 102 252 (Polychromatic418967fa.accept_24_11_6_12_1_15281 83 102 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 102 252 2 41 51 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 102 252 3 27 34 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 102 252 2 40 51 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 102 252
  (Polychromatic418967fa.accept_19_3_7_5_1_12632 79 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 102 252 6 13 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 102 252 (Polychromatic418967fa.accept_20_17_2_12_1_8168 77 102 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 102 252 2 38 51 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 102 252 3 25 34 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 102 252 2 37 51 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 102 252
  (Polychromatic418967fa.accept_11_7_3_10_1_1461 73 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 102 252 6 12 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 102 252 (Polychromatic418967fa.accept_13_6_11_5_1_133 71 102 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 102 252 2 35 51 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 102 252 3 23 34 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 102 252 2 34 51 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 102 252
  (Polychromatic418967fa.accept_19_10_7_5_1_5653 67 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 102 252 6 11 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 102 252 (Polychromatic418967fa.accept_22_21_14_10_1_12143 65 102 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 102 252 2 32 51 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 102 252 3 21 34 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 102 252 2 31 51 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 102 252
  (Polychromatic418967fa.accept_24_13_6_12_1_10353 61 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 60 102 252 6 10 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 59 102 252 (Polychromatic418967fa.accept_13_7_11_5_1_2302 59 102 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 102 252 2 29 51 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 102 252 3 19 34 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 102 252 2 28 51 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 102 252
  (Polychromatic418967fa.accept_13_3_11_5_1_2348 55 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 102 252 6 9 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 102 252 (Polychromatic418967fa.accept_24_5_6_12_1_13633 53 102 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 102 252 2 26 51 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 102 252 3 17 34 84 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 102 252 2 25 51 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 102 252
  (Polychromatic418967fa.accept_20_9_2_12_1_5144 49 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 102 252 6 8 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 102 252 (Polychromatic418967fa.accept_19_9_7_5_1_9887 47 102 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 102 252 2 23 51 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 102 252 3 15 34 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 102 252 2 22 51 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 102 252
  (Polychromatic418967fa.accept_22_21_14_10_1_12143 43 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 42 102 252 6 7 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 41 102 252 (Polychromatic418967fa.accept_19_3_7_5_1_12632 41 102 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 102 252 2 20 51 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 102 252 3 13 34 84 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 102 252 2 19 51 126
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 102 252
  (Polychromatic418967fa.accept_20_17_2_12_1_8168 37 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 36 102 252 6 6 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 35 102 252 (Polychromatic418967fa.accept_23_12_10_22_1_8787 35 102 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 102 252 2 17 51 126 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 102 252 3 11 34 84
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 102 252 2 16 51
  126 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 102 252
  (Polychromatic418967fa.accept_19_12_7_5_1_5725 31 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 102 252 6 5 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 102 252 (Polychromatic418967fa.accept_11_7_3_10_1_1461 29 102 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 102 252 2 14 51 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 102 252 3 9 34 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 102 252 2 13 51 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 102 252
  (Polychromatic418967fa.accept_19_6_7_5_1_256 25 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 102 252 6 4 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 102 252 (Polychromatic418967fa.accept_22_1_14_10_1_15279 23 102 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 102 252 2 11 51 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 102 252 3 7 34 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 102 252 2 10 51 126 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 102 252
  (Polychromatic418967fa.accept_13_6_11_5_1_133 19 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 102 252 6 3 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 102 252 (Polychromatic418967fa.accept_19_17_7_5_1_1883 17 102 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 102 252 2 8 51 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 102 252 3 5 34 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 102 252 2 7 51 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 102 252
  (Polychromatic418967fa.accept_19_13_7_5_1_5712 13 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 102 252 6 2 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 102 252 (Polychromatic418967fa.accept_22_11_14_10_1_15280 11 102 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 102 252 2 5 51 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 102 252 3 3 34 84 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 102 252 2 4 51 126 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 102 252
  (Polychromatic418967fa.accept_11_7_3_10_1_1461 7 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 102 252 6 1 17 42 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 102 252 (Polychromatic418967fa.accept_23_5_10_22_1_15244 5 102 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 102 252 2 2 51 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 102 252 3 1 34 84 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 102 252 2 1 51 126 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 102 252
  (Polychromatic418967fa.accept_22_1_14_10_1_15279 1 102 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 102
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  101 252 (allA_succ_of_accept 100 101 252 (accept_3_4 100 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 101 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 99 101 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 101 252 (Polychromatic418967fa.accept_15_8_11_12_1_1626 98 101
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 101 252 (accept_3_4 97 101
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 101 252
  (Polychromatic418967fa.accept_10_6_1_2_1_874 96 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 101 252 (Polychromatic418967fa.accept_13_4_10_5_1_1644 95 101 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 101 252 (accept_3_4 94 101 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 101 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 93 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 101 252
  (Polychromatic418967fa.accept_24_20_5_12_1_6633 92 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 91 101 252 (accept_3_4 91 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 90 101 252 (Polychromatic418967fa.accept_16_10_5_12_1_4925 90 101 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 101 252 (Polychromatic418967fa.accept_8_1_5_4_1_388
  89 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 101 252 (accept_3_4 88
  101 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 101 252
  (Polychromatic418967fa.accept_16_7_5_12_1_4824 87 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 101 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 86 101 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 101 252 (accept_3_4 85 101 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 101 252 (Polychromatic418967fa.accept_13_6_10_5_1_1648 84 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 101 252
  (Polychromatic418967fa.accept_10_3_1_2_1_521 83 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 101 252 (accept_3_4 82 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 101 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 81 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 101 252 (Polychromatic418967fa.accept_13_2_10_5_1_1643 80 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 101 252 (accept_3_4 79 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 101 252 (Polychromatic418967fa.accept_11_1_2_10_1_1426 78 101
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 101 252
  (Polychromatic418967fa.accept_19_1_6_5_1_4319 77 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 101 252 (accept_3_4 76 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 101 252 (Polychromatic418967fa.accept_19_18_6_5_1_4321 75 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 101 252 (Polychromatic418967fa.accept_15_14_11_12_1_4440 74 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 101 252 (accept_3_4 73 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 101 252 (Polychromatic418967fa.accept_16_8_5_12_1_3812 72 101
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 101 252
  (Polychromatic418967fa.accept_13_6_10_5_1_1648 71 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 101 252 (accept_3_4 70 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 101 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 69 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 101 252 (Polychromatic418967fa.accept_15_8_11_12_1_1626 68 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 101 252 (accept_3_4 67 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 101 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 66 101
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 101 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 65 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 101 252 (accept_3_4 64 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 101 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 63 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 101 252 (Polychromatic418967fa.accept_17_11_16_14_1_6760 62 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 101 252 (accept_3_4 61 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 101 252 (Polychromatic418967fa.accept_13_8_10_5_1_977 60 101
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 101 252
  (Polychromatic418967fa.accept_10_9_1_2_1_522 59 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 101 252 (accept_3_4 58 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 101 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 57 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 101 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 56 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 101 252 (accept_3_4 55 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 101 252 (Polychromatic418967fa.accept_13_2_10_5_1_1643 54 101
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 101 252
  (Polychromatic418967fa.accept_10_3_1_2_1_521 53 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 101 252 (accept_3_4 52 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 101 252 (Polychromatic418967fa.accept_20_11_1_12_1_3803 51 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 101 252 (Polychromatic418967fa.accept_27_23_20_9_1_15278 50 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 101 252 (accept_3_4 49 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 101 252 (Polychromatic418967fa.accept_26_22_23_18_1_15234 48
  101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 101 252
  (Polychromatic418967fa.accept_13_8_10_5_1_977 47 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 101 252 (accept_3_4 46 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 101 252 (Polychromatic418967fa.accept_11_1_2_10_1_1426 45 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 101 252 (Polychromatic418967fa.accept_15_14_11_12_1_4440 44 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 101 252 (accept_3_4 43 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 101 252 (Polychromatic418967fa.accept_16_10_5_12_1_4925 42 101
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 101 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 41 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 101 252 (accept_3_4 40 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 101 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 39 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 101 252 (Polychromatic418967fa.accept_15_8_11_12_1_1626 38 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 101 252 (accept_3_4 37 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 101 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 36 101
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 101 252
  (Polychromatic418967fa.accept_23_12_9_22_1_15277 35 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 101 252 (accept_3_4 34 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 101 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 33 101 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 101 252 (Polychromatic418967fa.accept_13_6_10_5_1_1648 32 101
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 101 252 (accept_3_4 31 101
  252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 101 252
  (Polychromatic418967fa.accept_13_4_10_5_1_1644 30 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 101 252 (Polychromatic418967fa.accept_10_9_1_2_1_522 29 101 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 101 252 (accept_3_4 28 101 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 101 252 (Polychromatic418967fa.accept_22_5_13_10_1_15276 27 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 101 252
  (Polychromatic418967fa.accept_10_6_1_2_1_874 26 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 101 252 (accept_3_4 25 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 101 252 (Polychromatic418967fa.accept_16_8_5_12_1_3812 24 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 101 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 23 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 101 252 (accept_3_4 22 101 252 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 101 252 (Polychromatic418967fa.accept_13_8_10_5_1_977 21 101
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 101 252
  (Polychromatic418967fa.accept_16_4_5_12_1_2749 20 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 101 252 (accept_3_4 19 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 101 252 (Polychromatic418967fa.accept_19_18_6_5_1_4321 18 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 101 252 (Polychromatic418967fa.accept_8_1_5_4_1_388 17 101 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 101 252 (accept_3_4 16 101 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 101 252 (Polychromatic418967fa.accept_13_2_10_5_1_1643 15 101 252
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 101 252
  (Polychromatic418967fa.accept_15_14_11_12_1_4440 14 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 101 252 (accept_3_4 13 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 101 252 (Polychromatic418967fa.accept_11_1_2_10_1_1426 12 101 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 101 252 (Polychromatic418967fa.accept_17_11_16_14_1_6760 11
  101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 101 252 (accept_3_4 10
  101 252 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 101 252
  (Polychromatic418967fa.accept_8_1_5_4_1_388 9 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 101 252 (Polychromatic418967fa.accept_13_8_10_5_1_977 8 101 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 101 252 (accept_3_4 7 101 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 101 252 (Polychromatic418967fa.accept_10_6_1_2_1_874 6 101 252 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 101 252
  (Polychromatic418967fa.accept_22_5_13_10_1_15276 5 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 101 252 (accept_3_4 4 101 252 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 101 252 (Polychromatic418967fa.accept_10_3_1_2_1_521 3 101 252 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 101 252 (Polychromatic418967fa.accept_13_2_10_5_1_1643 2 101
  252 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 101 252 (accept_3_4 1 101 252
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 101
  252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (Polychromatic418967fa.branch_252_segment_000))))))))))))))))))))))))))))))))))))))))))


