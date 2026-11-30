-- Prove2me | Definitions.hex_c3.hex_40.Def_Polychromatic418967fa_Branch277_Segment000
-- name    : Polychromatic418967fa_Branch277_Segment000
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:50:54.553084+00:00
-- url     : https://prove2.me/theorems/c340f15f-d8b2-4c86-97dd-fc1bd753ba67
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

def Polychromatic418967fa.branch_277_segment_000 : allB 123 277 :=
  allB_succ 122 277 (allA_of_3_1 122 122 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 121 277
  (allA_succ_of_accept 120 121 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 120 121 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 121 277 (accept_3_3 119 121 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 118 121 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 118 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 121 277
  (Polychromatic418967fa.accept_7_5_2_4_1_126 117 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 116 121 277 (accept_3_3 116 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  115 121 277 (Polychromatic418967fa.accept_15_10_1_7_1_5207 115 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 114 121 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 114 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 121 277 (accept_3_3 113 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 121 277 (Polychromatic418967fa.accept_18_4_13_7_1_5395 112
  121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 121 277
  (Polychromatic418967fa.accept_7_6_2_4_1_291 111 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 121 277 (accept_3_3 110 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 121 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 109 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 108 121 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 108 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 121 277 (accept_3_3 107 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 121 277 (Polychromatic418967fa.accept_10_6_1_7_1_342 106 121
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 121 277
  (Polychromatic418967fa.accept_9_6_4_7_1_300 105 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 121 277 (accept_3_3 104 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 121 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 103 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 121 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 102 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 121 277 (accept_3_3 101 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 121 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 100 121
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 121 277
  (Polychromatic418967fa.accept_15_9_1_7_1_1350 99 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 121 277 (accept_3_3 98 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 121 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 97 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 121 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 96 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 121 277 (accept_3_3 95 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 121 277 (Polychromatic418967fa.accept_10_4_1_7_1_371 94 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 121 277
  (Polychromatic418967fa.accept_9_3_4_7_1_89 93 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 121 277 (accept_3_3 92 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 121 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 91 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 121 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 90 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 121 277 (accept_3_3 89 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 121 277 (Polychromatic418967fa.accept_17_3_2_5_1_2556 88 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 121 277
  (Polychromatic418967fa.accept_9_6_4_7_1_300 87 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 121 277 (accept_3_3 86 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 121 277 (Polychromatic418967fa.accept_15_10_1_7_1_5207 85 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 121 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 84 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 121 277 (accept_3_3 83 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 121 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 82 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 121 277
  (Polychromatic418967fa.accept_15_6_1_7_1_4079 81 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 121 277 (accept_3_3 80 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 121 277 (Polychromatic418967fa.accept_24_7_1_13_1_17002 79 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 121 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 78 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 121 277 (accept_3_3 77 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 121 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 76 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 121 277
  (Polychromatic418967fa.accept_7_5_2_4_1_126 75 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 121 277 (accept_3_3 74 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 121 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 73 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 121 277 (Polychromatic418967fa.accept_14_2_9_11_1_3054 72 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 121 277 (accept_3_3 71 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 121 277 (Polychromatic418967fa.accept_15_10_1_7_1_5207 70 121
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 121 277
  (Polychromatic418967fa.accept_7_6_2_4_1_291 69 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 121 277 (accept_3_3 68 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 121 277 (Polychromatic418967fa.accept_17_16_2_5_1_6031 67 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 121 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 66 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 121 277 (accept_3_3 65 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 121 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 64 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 121 277
  (Polychromatic418967fa.accept_22_19_11_13_1_10981 63 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 121 277 (accept_3_3 62 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 121 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 61 121 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 121 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 60 121 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 121 277 (accept_3_3 59 121 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 121 277
  (Polychromatic418967fa.accept_14_2_9_11_1_3054 58 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 121 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 57 121 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 121 277 (accept_3_3 56 121 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 121 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 55 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 121 277 (Polychromatic418967fa.accept_7_5_2_4_1_126
  54 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 121 277 (accept_3_3 53
  121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 121 277
  (Polychromatic418967fa.accept_8_4_1_5_1_186 52 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 121 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 51 121 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 121 277 (accept_3_3 50 121 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 121 277 (Polychromatic418967fa.accept_16_1_9_5_1_5443 49 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 121 277
  (Polychromatic418967fa.accept_7_6_2_4_1_291 48 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 121 277 (accept_3_3 47 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 121 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 46 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 121 277 (Polychromatic418967fa.accept_16_13_9_5_1_3302 45 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 121 277 (accept_3_3 44 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 121 277 (Polychromatic418967fa.accept_16_11_9_5_1_4412 43 121
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 121 277
  (Polychromatic418967fa.accept_9_6_4_7_1_300 42 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 121 277 (accept_3_3 41 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 121 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 40 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 121 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 39 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 121 277 (accept_3_3 38 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 121 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 37 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 121 277
  (Polychromatic418967fa.accept_8_4_1_5_1_186 36 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 121 277 (accept_3_3 35 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 121 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 34 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 121 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 33 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 121 277 (accept_3_3 32 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 121 277 (Polychromatic418967fa.accept_17_14_2_5_1_3560 31 121 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 121 277
  (Polychromatic418967fa.accept_9_3_4_7_1_89 30 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 121 277 (accept_3_3 29 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 121 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 28 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 121 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 27 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 121 277 (accept_3_3 26 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 121 277 (Polychromatic418967fa.accept_15_10_1_7_1_5207 25 121 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 121 277
  (Polychromatic418967fa.accept_9_6_4_7_1_300 24 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 121 277 (accept_3_3 23 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 121 277 (Polychromatic418967fa.accept_18_4_13_7_1_5395 22 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 121 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 21 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 121 277 (accept_3_3 20 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 121 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 19 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 121 277
  (Polychromatic418967fa.accept_19_18_7_11_1_7552 18 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 121 277 (accept_3_3 17 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 121 277 (Polychromatic418967fa.accept_10_6_1_7_1_342 16 121 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 121 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 15 121 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 121 277 (accept_3_3 14 121 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 121 277 (Polychromatic418967fa.accept_7_6_2_4_1_291
  13 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 121 277
  (Polychromatic418967fa.accept_7_5_2_4_1_126 12 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 121 277 (accept_3_3 11 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 121 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 10 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 121 277 (Polychromatic418967fa.accept_15_9_1_7_1_1350 9 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 121 277 (accept_3_3 8 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 121 277 (Polychromatic418967fa.accept_21_7_16_4_1_9713 7 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 121 277
  (Polychromatic418967fa.accept_7_6_2_4_1_291 6 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 121 277 (accept_3_3 5 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  121 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 4 121 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 121 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 3 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 121 277 (accept_3_3 2 121 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 121 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 1 121 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 121
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 120 277 (allA_succ_of_accept 119 120 277 (accept_3_3 119 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 120 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 118 120 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 120 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 117 120
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 120 277 (accept_3_3 116 120
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 120 277
  (Polychromatic418967fa.accept_7_3_1_4_1_121 115 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 114 120 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 114 120 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 120 277 (accept_3_3 113 120 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 112 120 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 112 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 120 277
  (Polychromatic418967fa.accept_11_1_10_2_1_58 111 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 120 277 (accept_3_3 110 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 120 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 109 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 108 120 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 108 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 120 277 (accept_3_3 107 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 120 277 (Polychromatic418967fa.accept_17_4_1_5_1_2554 106 120
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 120 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 105 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 120 277 (accept_3_3 104 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 120 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 103 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 120 277 (Polychromatic418967fa.accept_14_4_8_11_1_794 102 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 120 277 (accept_3_3 101 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 120 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 100 120 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 120 277
  (Polychromatic418967fa.accept_16_3_8_5_1_6790 99 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 120 277 (accept_3_3 98 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 120 277 (Polychromatic418967fa.accept_22_9_10_13_1_17001 97 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 120 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 96 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 120 277 (accept_3_3 95 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 120 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 94 120 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 120 277
  (Polychromatic418967fa.accept_16_13_8_5_1_3298 93 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 120 277 (accept_3_3 92 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 120 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 91 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 120 277 (Polychromatic418967fa.accept_13_12_3_4_1_928 90 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 120 277 (accept_3_3 89 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 120 277 (Polychromatic418967fa.accept_14_4_8_11_1_794 88 120
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 120 277
  (Polychromatic418967fa.accept_7_3_1_4_1_121 87 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 120 277 (accept_3_3 86 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 120 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 85 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 120 277 (Polychromatic418967fa.accept_16_4_8_5_1_3317 84 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 120 277 (accept_3_3 83 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 120 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 82 120 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 120 277
  (Polychromatic418967fa.accept_19_5_6_11_1_6069 81 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 120 277 (accept_3_3 80 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 120 277 (Polychromatic418967fa.accept_13_1_3_4_1_925 79 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 120 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 78 120 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 120 277 (accept_3_3 77 120 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 120 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 76 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 120 277
  (Polychromatic418967fa.accept_7_5_1_4_1_122 75 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 120 277 (accept_3_3 74 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 120 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 73 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 120 277 (Polychromatic418967fa.accept_13_7_3_4_1_459 72 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 120 277 (accept_3_3 71 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 120 277 (Polychromatic418967fa.accept_19_13_6_11_1_7600 70 120
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 120 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 69 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 120 277 (accept_3_3 68 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 120 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 67 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 120 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 66 120 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 120 277 (accept_3_3 65 120 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 120 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 64 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 120 277
  (Polychromatic418967fa.accept_22_19_10_13_1_7775 63 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 120 277 (accept_3_3 62 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 120 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 61 120 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 120 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 60 120 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 120 277 (accept_3_3 59 120 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 120 277 (Polychromatic418967fa.accept_9_4_3_7_1_296
  58 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 120 277
  (Polychromatic418967fa.accept_17_6_1_5_1_3552 57 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 120 277 (accept_3_3 56 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 120 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 55 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 120 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 54 120 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 120 277 (accept_3_3 53 120 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 120 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 52 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 120 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 51 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 120 277 (accept_3_3 50 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 120 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 49 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 120 277 (Polychromatic418967fa.accept_21_6_15_4_1_5021 48 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 120 277 (accept_3_3 47 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 120 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 46 120 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 120 277
  (Polychromatic418967fa.accept_7_3_1_4_1_121 45 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 120 277 (accept_3_3 44 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 120 277 (Polychromatic418967fa.accept_16_11_8_5_1_4366 43 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 120 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 42 120 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 120 277 (accept_3_3 41 120 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 120 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 40 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 120 277
  (Polychromatic418967fa.accept_18_3_12_7_1_6728 39 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 120 277 (accept_3_3 38 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 120 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 37 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 120 277 (Polychromatic418967fa.accept_16_4_8_5_1_3317 36 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 120 277 (accept_3_3 35 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 120 277 (Polychromatic418967fa.accept_11_1_10_2_1_58 34 120
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 120 277
  (Polychromatic418967fa.accept_7_5_1_4_1_122 33 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 120 277 (accept_3_3 32 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 120 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 31 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 120 277 (Polychromatic418967fa.accept_21_9_15_4_1_2190 30 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 120 277 (accept_3_3 29 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 120 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 28 120 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 120 277
  (Polychromatic418967fa.accept_13_1_3_4_1_925 27 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 120 277 (accept_3_3 26 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 120 277 (Polychromatic418967fa.accept_13_12_3_4_1_928 25 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 120 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 24 120 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 120 277 (accept_3_3 23 120 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 120 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 22 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 120 277
  (Polychromatic418967fa.accept_17_4_1_5_1_2554 21 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 120 277 (accept_3_3 20 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 120 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 19 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 120 277 (Polychromatic418967fa.accept_14_4_8_11_1_794 18 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 120 277 (accept_3_3 17 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 120 277 (Polychromatic418967fa.accept_17_16_1_5_1_2600 16 120
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 120 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 15 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 120 277 (accept_3_3 14 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 120 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 13 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 120 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 12 120 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 120 277 (accept_3_3 11 120 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 120 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 10 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 120 277
  (Polychromatic418967fa.accept_21_9_15_4_1_2190 9 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 120 277 (accept_3_3 8 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  120 277 (Polychromatic418967fa.accept_13_7_3_4_1_459 7 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 120 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 6 120 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 120 277 (accept_3_3 5 120 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 120 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 4 120 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 120 277
  (Polychromatic418967fa.accept_7_3_1_4_1_121 3 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 120 277 (accept_3_3 2 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  120 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 1 120 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 120
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 119 277 (allA_of_3_1 119 119 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 118 277
  (allA_succ_of_accept 117 118 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 117 118 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 118 277 (accept_3_3 116 118 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 115 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 115 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 118 277
  (Polychromatic418967fa.accept_7_2_6_4_1_29 114 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 118 277 (accept_3_3 113 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  112 118 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 112 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 111 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 118 277 (accept_3_3 110 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 118 277 (Polychromatic418967fa.accept_10_9_8_7_1_714 109 118
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 118 277
  (Polychromatic418967fa.accept_7_3_6_4_1_30 108 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 118 277 (accept_3_3 107 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 118 277 (Polychromatic418967fa.accept_17_4_16_5_1_8635 106 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 105 118 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 105 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 118 277 (accept_3_3 104 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 103 118
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 118 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 102 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 118 277 (accept_3_3 101 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 118 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 100 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 118 277 (accept_3_3 98 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 97 118 277 (Polychromatic418967fa.accept_16_1_6_5_1_4385 97 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 118 277
  (Polychromatic418967fa.accept_7_5_6_4_1_117 96 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 118 277 (accept_3_3 95 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 118 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 94 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 118 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 93 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 118 277 (accept_3_3 92 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 91 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 118 277
  (Polychromatic418967fa.accept_20_10_18_17_1_11453 90 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 118 277 (accept_3_3 89 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 118 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 88 118 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 118 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 118 277 (accept_3_3 86 118 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 118 277 (Polychromatic418967fa.accept_9_4_1_7_1_293
  85 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 118 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 84 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 118 277 (accept_3_3 83 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 118 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 82 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 118 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 81 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 118 277 (accept_3_3 80 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 118 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 78 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 118 277 (accept_3_3 77 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 118 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 76 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 118 277 (accept_3_3 74 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 118 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 73 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 118 277
  (Polychromatic418967fa.accept_7_2_6_4_1_29 72 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 118 277 (accept_3_3 71 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 118 277 (Polychromatic418967fa.accept_13_5_1_4_1_3966 70 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 118 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 69 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 118 277 (accept_3_3 68 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 118 277
  (Polychromatic418967fa.accept_7_3_6_4_1_30 66 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 118 277 (accept_3_3 65 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 118 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 64 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 118 277 (accept_3_3 62 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 118 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 61 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 118 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 60 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 118 277 (accept_3_3 59 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 118 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 58 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 118 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 57 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 118 277 (accept_3_3 56 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 118 277
  (Polychromatic418967fa.accept_7_5_6_4_1_117 54 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 118 277 (accept_3_3 53 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 118 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 52 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 118 277 (accept_3_3 50 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 118 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 49 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 118 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 48 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 118 277 (accept_3_3 47 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 118 277 (Polychromatic418967fa.accept_22_2_8_13_1_10977 46 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 118 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 45 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 118 277 (accept_3_3 44 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 118 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 42 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 118 277 (accept_3_3 41 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 118 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 40 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 118 277 (accept_3_3 38 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 118 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 37 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 118 277
  (Polychromatic418967fa.accept_13_10_1_4_1_3103 36 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 118 277 (accept_3_3 35 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 118 277 (Polychromatic418967fa.accept_19_15_4_11_1_7652 34 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 118 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 33 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 118 277 (accept_3_3 32 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 118 277
  (Polychromatic418967fa.accept_7_2_6_4_1_29 30 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 118 277 (accept_3_3 29 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 118 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 28 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 118 277 (accept_3_3 26 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 118 277 (Polychromatic418967fa.accept_10_5_8_7_1_2174 25 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 118 277
  (Polychromatic418967fa.accept_7_3_6_4_1_30 24 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 118 277 (accept_3_3 23 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 118 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 22 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 118 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 21 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 118 277 (accept_3_3 20 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 118 277
  (Polychromatic418967fa.accept_13_5_1_4_1_3966 18 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 118 277 (accept_3_3 17 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 118 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 16 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 118 277 (accept_3_3 14 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 118 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 13 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 118 277
  (Polychromatic418967fa.accept_7_5_6_4_1_117 12 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 118 277 (accept_3_3 11 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 118 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 10 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 118 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 9 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 118 277 (accept_3_3 8 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 118 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 6 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 118 277 (accept_3_3 5 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  118 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 4 118 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 118 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 118 277 (accept_3_3 2 118 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 118 277 (Polychromatic418967fa.accept_16_1_6_5_1_4385 1 118 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 118
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 117 277 (allA_succ_of_accept 116 117 277 (accept_3_3 116 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 117 277 (Polychromatic418967fa.accept_15_10_12_7_1_1358 115 117 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 117 277 (Polychromatic418967fa.accept_7_2_5_4_1_115
  114 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 117 277 (accept_3_3
  113 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 117 277
  (Polychromatic418967fa.accept_6_4_3_1_1_57 112 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 111 117 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 111 117 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 117 277 (accept_3_3 110 117 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 117 277 (Polychromatic418967fa.accept_15_4_12_7_1_3115 109 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 117 277
  (Polychromatic418967fa.accept_11_9_7_2_1_1068 108 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 117 277 (accept_3_3 107 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 106 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 117 277 (Polychromatic418967fa.accept_19_10_3_11_1_7587 105 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 117 277 (accept_3_3 104 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 117 277 (Polychromatic418967fa.accept_19_8_3_11_1_6048 103
  117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 117 277
  (Polychromatic418967fa.accept_21_18_12_4_1_4967 102 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 117 277 (accept_3_3 101 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 100 117 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 117 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 99 117 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 117 277 (accept_3_3 98 117 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 117 277 (Polychromatic418967fa.accept_7_6_5_4_1_297
  97 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 117 277
  (Polychromatic418967fa.accept_15_6_12_7_1_1360 96 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 117 277 (accept_3_3 95 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 94 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 117 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 93 117 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 117 277 (accept_3_3 92 117 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 117 277 (Polychromatic418967fa.accept_21_7_12_4_1_6493 91 117 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 117 277
  (Polychromatic418967fa.accept_7_6_5_4_1_297 90 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 117 277 (accept_3_3 89 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 117 277 (Polychromatic418967fa.accept_12_3_9_1_1_290 87 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 117 277 (accept_3_3 86 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 117 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 85 117 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 117 277
  (Polychromatic418967fa.accept_19_8_3_11_1_6048 84 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 117 277 (accept_3_3 83 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 82 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 117 277 (Polychromatic418967fa.accept_15_6_12_7_1_1360 81 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 117 277 (accept_3_3 80 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 117 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 79 117 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 117 277
  (Polychromatic418967fa.accept_7_1_5_4_1_134 78 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 117 277 (accept_3_3 77 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 117 277 (Polychromatic418967fa.accept_11_9_7_2_1_1068 75 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 117 277 (accept_3_3 74 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 117 277 (Polychromatic418967fa.accept_24_1_21_13_1_15451 73
  117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 117 277
  (Polychromatic418967fa.accept_7_2_5_4_1_115 72 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 117 277 (accept_3_3 71 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 70 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 117 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 69 117 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 117 277 (accept_3_3 68 117 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 117 277 (Polychromatic418967fa.accept_19_10_3_11_1_7587 67 117 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 117 277
  (Polychromatic418967fa.accept_15_6_12_7_1_1360 66 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 117 277 (accept_3_3 65 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 117 277 (Polychromatic418967fa.accept_12_3_9_1_1_290 63 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 117 277 (accept_3_3 62 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 117 277 (Polychromatic418967fa.accept_17_10_15_5_1_3606 61 117
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 117 277
  (Polychromatic418967fa.accept_18_6_9_7_1_2905 60 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 117 277 (accept_3_3 59 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 117 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 57 117 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 117 277 (accept_3_3 56 117 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 117 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 55 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 117 277
  (Polychromatic418967fa.accept_23_8_2_1_1_15491 54 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 117 277 (accept_3_3 53 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 117 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 51 117 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 117 277 (accept_3_3 50 117 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 117 277 (Polychromatic418967fa.accept_15_4_12_7_1_3115 49 117 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 117 277
  (Polychromatic418967fa.accept_7_6_5_4_1_297 48 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 117 277 (accept_3_3 47 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 117 277 (Polychromatic418967fa.accept_17_11_15_5_1_3547 45 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 117 277 (accept_3_3 44 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 117 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 43 117 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 117 277
  (Polychromatic418967fa.accept_11_9_7_2_1_1068 42 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 117 277 (accept_3_3 41 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 117 277 (Polychromatic418967fa.accept_12_3_9_1_1_290 39 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 117 277 (accept_3_3 38 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 117 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 37 117 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 117 277
  (Polychromatic418967fa.accept_7_1_5_4_1_134 36 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 117 277 (accept_3_3 35 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 117 277 (Polychromatic418967fa.accept_15_3_12_7_1_1346 33 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 117 277 (accept_3_3 32 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 117 277 (Polychromatic418967fa.accept_11_9_7_2_1_1068 31 117
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 117 277
  (Polychromatic418967fa.accept_7_2_5_4_1_115 30 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 117 277 (accept_3_3 29 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 117 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 27 117 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 117 277 (accept_3_3 26 117 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 117 277 (Polychromatic418967fa.accept_15_10_12_7_1_1358 25 117 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 117 277
  (Polychromatic418967fa.accept_17_7_15_5_1_3649 24 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 117 277 (accept_3_3 23 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 117 277 (Polychromatic418967fa.accept_15_6_12_7_1_1360 21 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 117 277 (accept_3_3 20 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 117 277 (Polychromatic418967fa.accept_15_4_12_7_1_3115 19 117
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 117 277
  (Polychromatic418967fa.accept_15_3_12_7_1_1346 18 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 117 277 (accept_3_3 17 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 117 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 15 117 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 117 277 (accept_3_3 14 117 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 117 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 13 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 117 277
  (Polychromatic418967fa.accept_19_12_3_11_1_9075 12 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 117 277 (accept_3_3 11 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 117 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 117 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 9 117 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 117 277 (accept_3_3 8 117 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 117 277 (Polychromatic418967fa.accept_17_7_15_5_1_3649
  7 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 117 277
  (Polychromatic418967fa.accept_7_6_5_4_1_297 6 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 117 277 (accept_3_3 5 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  117 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 117 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 117 277 (Polychromatic418967fa.accept_12_3_9_1_1_290 3 117 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 117 277 (accept_3_3 2 117 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 117 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 1 117 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 117
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 116 277 (allA_of_3_1 116 116 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 115 277
  (allA_succ_of_accept 114 115 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 114 115 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 115 277 (accept_3_3 113 115 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 112 115 277 (Polychromatic418967fa.accept_10_2_5_7_1_1124 112 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 115 277
  (Polychromatic418967fa.accept_7_6_3_4_1_294 111 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 115 277 (accept_3_3 110 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 115 277 (Polychromatic418967fa.accept_15_4_10_7_1_1356 109 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 108 115 277 (Polychromatic418967fa.accept_10_8_5_7_1_358 108 115 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 115 277 (accept_3_3 107 115 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 115 277 (Polychromatic418967fa.accept_4_2_3_1_1_2
  106 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 115 277
  (Polychromatic418967fa.accept_14_7_3_11_1_2199 105 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 115 277 (accept_3_3 104 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 115 277 (Polychromatic418967fa.accept_10_3_5_7_1_330 103 115 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 115 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 115 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 115 277 (accept_3_3 101 115 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 115 277
  (Polychromatic418967fa.accept_17_15_13_5_1_9877 100 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 115 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 99 115 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 115 277 (accept_3_3 98 115 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 97 115 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 97 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 115 277
  (Polychromatic418967fa.accept_11_8_5_2_1_1629 96 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 115 277 (accept_3_3 95 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 115 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 115 277 (Polychromatic418967fa.accept_10_3_5_7_1_330 93 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 115 277 (accept_3_3 92 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 115 277 (Polychromatic418967fa.accept_14_7_3_11_1_2199 91 115
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 115 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 90 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 115 277 (accept_3_3 89 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 115 277 (Polychromatic418967fa.accept_10_8_5_7_1_358 88 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 115 277 (Polychromatic418967fa.accept_15_12_10_7_1_1357 87 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 115 277 (accept_3_3 86 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 115 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 85 115 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 115 277
  (Polychromatic418967fa.accept_13_6_11_4_1_938 84 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 115 277 (accept_3_3 83 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 115 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 115 277 (Polychromatic418967fa.accept_25_6_15_2_1_4439 81 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 115 277 (accept_3_3 80 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 115 277 (Polychromatic418967fa.accept_15_4_10_7_1_1356 79 115
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 115 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 78 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 115 277 (accept_3_3 77 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 115 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 76 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 115 277 (Polychromatic418967fa.accept_13_10_11_4_1_2248 75 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 115 277 (accept_3_3 74 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 115 277 (Polychromatic418967fa.accept_10_3_5_7_1_330 73 115
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 115 277
  (Polychromatic418967fa.accept_10_2_5_7_1_1124 72 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 115 277 (accept_3_3 71 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 115 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 115 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 69 115 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 115 277 (accept_3_3 68 115 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 115 277 (Polychromatic418967fa.accept_13_2_11_4_1_445 67 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 115 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 66 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 115 277 (accept_3_3 65 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 115 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 64 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 115 277 (Polychromatic418967fa.accept_10_3_5_7_1_330 63 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 115 277 (accept_3_3 62 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 115 277 (Polychromatic418967fa.accept_15_1_10_7_1_4087 61 115
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 115 277
  (Polychromatic418967fa.accept_13_8_11_4_1_1553 60 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 115 277 (accept_3_3 59 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 115 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 115 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 57 115 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 115 277 (accept_3_3 56 115 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 115 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 55 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 115 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 54 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 115 277 (accept_3_3 53 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 115 277 (Polychromatic418967fa.accept_10_2_5_7_1_1124 52 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 115 277 (Polychromatic418967fa.accept_13_12_11_4_1_3111 51 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 115 277 (accept_3_3 50 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 115 277 (Polychromatic418967fa.accept_13_10_11_4_1_2248 49 115
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 115 277
  (Polychromatic418967fa.accept_7_6_3_4_1_294 48 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 115 277 (accept_3_3 47 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 115 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 115 277 (Polychromatic418967fa.accept_13_6_11_4_1_938 45 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 115 277 (accept_3_3 44 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 115 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 43 115 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 115 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 42 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 115 277 (accept_3_3 41 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 115 277 (Polychromatic418967fa.accept_16_8_3_5_1_5512 40 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 115 277 (Polychromatic418967fa.accept_20_19_15_17_1_7059 39 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 115 277 (accept_3_3 38 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 115 277 (Polychromatic418967fa.accept_19_18_1_11_1_10478 37
  115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 115 277
  (Polychromatic418967fa.accept_7_1_3_4_1_128 36 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 115 277 (accept_3_3 35 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 115 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 115 277 (Polychromatic418967fa.accept_10_3_5_7_1_330 33 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 115 277 (accept_3_3 32 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 115 277 (Polychromatic418967fa.accept_15_1_10_7_1_4087 31 115
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 115 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 30 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 115 277 (accept_3_3 29 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 115 277 (Polychromatic418967fa.accept_10_8_5_7_1_358 28 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 115 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 27 115 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 115 277 (accept_3_3 26 115 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 115 277 (Polychromatic418967fa.accept_13_12_11_4_1_3111 25 115 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 115 277
  (Polychromatic418967fa.accept_16_8_3_5_1_5512 24 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 115 277 (accept_3_3 23 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 115 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 115 277 (Polychromatic418967fa.accept_13_8_11_4_1_1553 21 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 115 277 (accept_3_3 20 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 115 277 (Polychromatic418967fa.accept_11_8_5_2_1_1629 19 115
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 115 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 115 277 (accept_3_3 17 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 115 277 (Polychromatic418967fa.accept_15_1_10_7_1_4087 16 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 115 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 15 115 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 115 277 (accept_3_3 14 115 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 115 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 13 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 115 277
  (Polychromatic418967fa.accept_10_2_5_7_1_1124 12 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 115 277 (accept_3_3 11 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 115 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 115 277 (Polychromatic418967fa.accept_17_9_13_5_1_3512 9 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 115 277 (accept_3_3 8 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 115 277 (Polychromatic418967fa.accept_13_7_11_4_1_2247 7 115
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 115 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 115 277 (accept_3_3 5 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  115 277 (Polychromatic418967fa.accept_15_4_10_7_1_1356 4 115 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 115 277 (Polychromatic418967fa.accept_10_3_5_7_1_330 3 115 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 115 277 (accept_3_3 2 115 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 115 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 1 115 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 115
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 114 277 (allA_succ_of_accept 113 114 277 (accept_3_3 113 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 114 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 112 114 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 114 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 111 114
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 114 277 (accept_3_3 110 114
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 114 277
  (Polychromatic418967fa.accept_9_1_6_7_1_285 109 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 108 114 277 (Polychromatic418967fa.accept_11_9_4_2_1_600 108 114 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 114 277 (accept_3_3 107 114 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 106 114 277 (Polychromatic418967fa.accept_15_1_9_7_1_3130 106 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 114 277
  (Polychromatic418967fa.accept_11_6_4_2_1_599 105 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 114 277 (accept_3_3 104 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 114 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 103 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 114 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 102 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 114 277 (accept_3_3 101 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 114 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 100 114
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 114 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 99 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 114 277 (accept_3_3 98 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 114 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 97 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 114 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 96 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 114 277 (accept_3_3 95 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 114 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 94 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 114 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 93 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 114 277 (accept_3_3 92 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 114 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 91 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 114 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 90 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 114 277 (accept_3_3 89 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 114 277 (Polychromatic418967fa.accept_15_13_9_7_1_2194 88 114 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 114 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 87 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 114 277 (accept_3_3 86 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 114 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 85 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 114 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 84 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 114 277 (accept_3_3 83 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 114 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 82 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 114 277
  (Polychromatic418967fa.accept_10_1_4_7_1_374 81 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 114 277 (accept_3_3 80 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 114 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 114 277 (Polychromatic418967fa.accept_17_10_12_5_1_6028 78 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 114 277 (accept_3_3 77 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 114 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 76 114 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 114 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 75 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 114 277 (accept_3_3 74 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 114 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 73 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 114 277 (Polychromatic418967fa.accept_10_2_4_7_1_352 72 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 114 277 (accept_3_3 71 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 114 277 (Polychromatic418967fa.accept_13_5_10_4_1_1564 70 114
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 114 277
  (Polychromatic418967fa.accept_7_6_2_4_1_291 69 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 114 277 (accept_3_3 68 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 114 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 114 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 66 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 114 277 (accept_3_3 65 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 114 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 64 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 114 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 114 277 (accept_3_3 62 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 114 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 61 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 114 277 (Polychromatic418967fa.accept_13_8_10_4_1_2270 60 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 114 277 (accept_3_3 59 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 114 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 58 114 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 114 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 57 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 114 277 (accept_3_3 56 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 114 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 114 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 54 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 114 277 (accept_3_3 53 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 114 277 (Polychromatic418967fa.accept_10_2_4_7_1_352 52 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 114 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 114 277 (accept_3_3 50 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 114 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 49 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 114 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 48 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 114 277 (accept_3_3 47 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 114 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 46 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 114 277
  (Polychromatic418967fa.accept_13_6_10_4_1_957 45 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 114 277 (accept_3_3 44 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 114 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 114 277 (Polychromatic418967fa.accept_10_2_4_7_1_352 42 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 114 277 (accept_3_3 41 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 114 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 40 114 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 114 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 114 277 (accept_3_3 38 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 114 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 37 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 114 277 (Polychromatic418967fa.accept_21_15_9_4_1_2207 36 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 114 277 (accept_3_3 35 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 114 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 34 114 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 114 277
  (Polychromatic418967fa.accept_7_5_2_4_1_126 33 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 114 277 (accept_3_3 32 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 114 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 114 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 30 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 114 277 (accept_3_3 29 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 114 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 28 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 114 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 114 277 (accept_3_3 26 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 114 277 (Polychromatic418967fa.accept_17_8_12_5_1_1577 25 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 114 277 (Polychromatic418967fa.accept_13_11_10_4_1_1565 24 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 114 277 (accept_3_3 23 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 114 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 22 114 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 114 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 21 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 114 277 (accept_3_3 20 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 114 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 114 277 (Polychromatic418967fa.accept_13_5_10_4_1_1564 18 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 114 277 (accept_3_3 17 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 114 277 (Polychromatic418967fa.accept_15_1_9_7_1_3130 16 114
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 114 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 114 277 (accept_3_3 14 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 114 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 13 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 114 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 12 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 114 277 (accept_3_3 11 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 114 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 10 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 114 277
  (Polychromatic418967fa.accept_11_9_4_2_1_600 9 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 114 277 (accept_3_3 8 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  114 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 114 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 6 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 114 277 (accept_3_3 5 114 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 114 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 4 114 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 114 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 3 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 114 277 (accept_3_3 2 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  114 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 1 114 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 114
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 113 277 (allA_of_3_1 113 113 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 112 277
  (allA_succ_of_accept 111 112 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 111 112 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 112 277 (accept_3_3 110 112 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 112 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 109 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 112 277
  (Polychromatic418967fa.accept_19_13_17_11_1_4716 108 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 112 277 (accept_3_3 107 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 112 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 106 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 112 277 (Polychromatic418967fa.accept_6_3_4_1_1_8
  105 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 112 277 (accept_3_3
  104 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 112 277
  (Polychromatic418967fa.accept_13_12_8_4_1_3099 103 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 112 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 102 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 112 277 (accept_3_3 101 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 112 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 100 112 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 99 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 112 277 (accept_3_3 98 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 112 277 (Polychromatic418967fa.accept_17_12_10_5_1_4756 97 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 112 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 96 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 112 277 (accept_3_3 95 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 112 277 (Polychromatic418967fa.accept_10_4_2_7_1_373 94 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 93 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 112 277 (accept_3_3 92 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 112 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 91 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 112 277 (Polychromatic418967fa.accept_13_12_8_4_1_3099 90 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 112 277 (accept_3_3 89 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 112 277 (Polychromatic418967fa.accept_13_10_8_4_1_3098 88 112
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 87 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 112 277 (accept_3_3 86 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 112 277 (Polychromatic418967fa.accept_10_5_2_7_1_345 85 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 112 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 84 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 112 277 (accept_3_3 83 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 112 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 82 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 81 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 112 277 (accept_3_3 80 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 112 277 (Polychromatic418967fa.accept_10_9_2_7_1_1096 79 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 112 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 78 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 112 277 (accept_3_3 77 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 112 277 (Polychromatic418967fa.accept_13_11_8_4_1_3950 76 112 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 75 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 112 277 (accept_3_3 74 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 112 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 73 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 112 277 (Polychromatic418967fa.accept_23_3_20_1_1_15515 72 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 112 277 (accept_3_3 71 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 112 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 70 112
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 69 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 112 277 (accept_3_3 68 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 112 277 (Polychromatic418967fa.accept_18_13_4_7_1_4086 67 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 112 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 66 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 112 277 (accept_3_3 65 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 112 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 64 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 63 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 112 277 (accept_3_3 62 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 112 277 (Polychromatic418967fa.accept_13_9_8_4_1_937 61 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 112 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 60 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 112 277 (accept_3_3 59 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 112 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 58 112 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 112 277 (accept_3_3 56 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 112 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 55 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 112 277 (Polychromatic418967fa.accept_10_4_2_7_1_373 54 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 112 277 (accept_3_3 53 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 112 277 (Polychromatic418967fa.accept_18_16_4_7_1_2927 52 112
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 51 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 112 277 (accept_3_3 50 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 112 277 (Polychromatic418967fa.accept_10_9_2_7_1_1096 49 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 112 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 48 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 112 277 (accept_3_3 47 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 112 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 46 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 112 277 (accept_3_3 44 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 112 277 (Polychromatic418967fa.accept_19_5_17_11_1_2225 43 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 112 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 42 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 112 277 (accept_3_3 41 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 112 277 (Polychromatic418967fa.accept_21_19_7_4_1_4994 40 112 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 112 277 (accept_3_3 38 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 112 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 37 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 112 277 (Polychromatic418967fa.accept_13_10_8_4_1_3098 36 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 112 277 (accept_3_3 35 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 112 277 (Polychromatic418967fa.accept_10_4_2_7_1_373 34 112
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 112 277 (accept_3_3 32 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 112 277 (Polychromatic418967fa.accept_17_14_10_5_1_8628 31 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 112 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 30 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 112 277 (accept_3_3 29 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 112 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 28 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 112 277 (accept_3_3 26 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 112 277 (Polychromatic418967fa.accept_10_5_2_7_1_345 25 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 112 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 24 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 112 277 (accept_3_3 23 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 112 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 22 112 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 112 277 (accept_3_3 20 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 112 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 19 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 112 277 (Polychromatic418967fa.accept_19_18_17_11_1_9064 18 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 112 277 (accept_3_3 17 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 112 277 (Polychromatic418967fa.accept_18_16_4_7_1_2927 16 112
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 112 277 (accept_3_3 14 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 112 277 (Polychromatic418967fa.accept_17_13_10_5_1_2566 13 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 112 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 12 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 112 277 (accept_3_3 11 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 112 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 10 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 112 277 (accept_3_3 8 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  112 277 (Polychromatic418967fa.accept_20_7_12_17_1_8580 7 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 112 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 6 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 112 277 (accept_3_3 5 112 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 112 277 (Polychromatic418967fa.accept_10_4_2_7_1_373 4 112 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 112 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 112 277 (accept_3_3 2 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  112 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 1 112 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 112
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 111 277 (allA_succ_of_accept 110 111 277 (accept_3_3 110 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 111 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 109 111 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 111 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 108 111
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 111 277 (accept_3_3 107 111
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 111 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 106 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 105 111 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 105 111 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 111 277 (accept_3_3 104 111 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 111 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 103 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 111 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 102 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 111 277 (accept_3_3 101 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 111 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 100 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 111 277 (Polychromatic418967fa.accept_17_14_9_5_1_4755 99 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 111 277 (accept_3_3 98 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 111 277 (Polychromatic418967fa.accept_13_6_7_4_1_2264 97 111
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 111 277
  (Polychromatic418967fa.accept_7_5_6_4_1_117 96 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 111 277 (accept_3_3 95 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 111 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 111 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 93 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 111 277 (accept_3_3 92 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 111 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 91 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 111 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 90 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 111 277 (accept_3_3 89 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 111 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 111 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 87 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 111 277 (accept_3_3 86 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 111 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 85 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 111 277
  (Polychromatic418967fa.accept_10_4_1_7_1_371 84 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 111 277 (accept_3_3 83 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 111 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 111 277 (Polychromatic418967fa.accept_12_9_3_1_1_303 81 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 111 277 (accept_3_3 80 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 111 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 79 111 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 111 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 78 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 111 277 (accept_3_3 77 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 111 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 111 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 75 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 111 277 (accept_3_3 74 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 111 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 73 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 111 277
  (Polychromatic418967fa.accept_7_2_6_4_1_29 72 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 111 277 (accept_3_3 71 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 111 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 111 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 69 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 111 277 (accept_3_3 68 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 111 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 67 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 111 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 66 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 111 277 (accept_3_3 65 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 111 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 111 277 (Polychromatic418967fa.accept_13_11_7_4_1_1561 63 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 111 277 (accept_3_3 62 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 111 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 61 111 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 111 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 60 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 111 277 (accept_3_3 59 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 111 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 111 277 (Polychromatic418967fa.accept_12_9_3_1_1_303 57 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 111 277 (accept_3_3 56 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 111 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 55 111 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 111 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 54 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 111 277 (accept_3_3 53 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 111 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 111 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 51 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 111 277 (accept_3_3 50 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 111 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 49 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 111 277
  (Polychromatic418967fa.accept_13_9_7_4_1_953 48 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 111 277 (accept_3_3 47 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 111 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 111 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 45 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 111 277 (accept_3_3 44 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 111 277 (Polychromatic418967fa.accept_11_10_1_2_1_1624 43 111 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 111 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 42 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 111 277 (accept_3_3 41 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 111 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 111 277 (Polychromatic418967fa.accept_21_18_6_4_1_5031 39 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 111 277 (accept_3_3 38 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 111 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 37 111 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 111 277
  (Polychromatic418967fa.accept_10_6_1_7_1_342 36 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 111 277 (accept_3_3 35 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 111 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 111 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 33 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 111 277 (accept_3_3 32 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 111 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 31 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 111 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 30 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 111 277 (accept_3_3 29 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 111 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 111 277 (Polychromatic418967fa.accept_15_12_6_7_1_1353 27 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 111 277 (accept_3_3 26 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 111 277 (Polychromatic418967fa.accept_11_3_1_2_1_1063 25 111
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 111 277
  (Polychromatic418967fa.accept_7_3_6_4_1_30 24 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 111 277 (accept_3_3 23 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 111 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 111 277 (Polychromatic418967fa.accept_11_10_1_2_1_1624 21 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 111 277 (accept_3_3 20 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 111 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 19 111 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 111 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 111 277 (accept_3_3 17 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 111 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 111 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 15 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 111 277 (accept_3_3 14 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 111 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 13 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 111 277
  (Polychromatic418967fa.accept_7_5_6_4_1_117 12 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 111 277 (accept_3_3 11 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 111 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 111 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 9 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 111 277 (accept_3_3 8 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 111 277 (Polychromatic418967fa.accept_17_7_9_5_1_2588 7 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 111 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 111 277 (accept_3_3 5 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  111 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 111 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 111 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 3 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 111 277 (accept_3_3 2 111 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 111 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 1 111 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 111
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 110 277 (allA_of_3_1 110 110 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 109 277
  (allA_succ_of_accept 108 109 277 (Polychromatic418967fa.accept_10_8_9_7_1_1118 108 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 109 277 (accept_3_3 107 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 106 109 277 (Polychromatic418967fa.accept_13_2_5_4_1_3926 106 109 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 109 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 105 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 109 277 (accept_3_3 104 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 109 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 103 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 109 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 102 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 109 277 (accept_3_3 101 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 109 277 (Polychromatic418967fa.accept_11_1_10_2_1_58 100 109
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 109 277
  (Polychromatic418967fa.accept_23_7_17_1_1_17000 99 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 109 277 (accept_3_3 98 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 109 277 (Polychromatic418967fa.accept_13_6_5_4_1_3924 97 109 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 109 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 96 109 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 109 277 (accept_3_3 95 109 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 109 277 (Polychromatic418967fa.accept_9_4_1_7_1_293
  94 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 109 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 93 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 109 277 (accept_3_3 92 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 109 277 (Polychromatic418967fa.accept_19_15_14_11_1_7682 91 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 109 277 (Polychromatic418967fa.accept_13_12_5_4_1_3133 90 109 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 109 277 (accept_3_3 89 109 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 109 277 (Polychromatic418967fa.accept_10_8_9_7_1_1118
  88 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 109 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 87 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 109 277 (accept_3_3 86 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 109 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 85 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 109 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 84 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 109 277 (accept_3_3 83 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 109 277 (Polychromatic418967fa.accept_10_2_9_7_1_720 82 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 109 277
  (Polychromatic418967fa.accept_16_1_13_5_1_2280 81 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 109 277 (accept_3_3 80 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 109 277 (Polychromatic418967fa.accept_13_1_5_4_1_463 79 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 109 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 78 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 109 277 (accept_3_3 77 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 109 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 76 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 109 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 75 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 109 277 (accept_3_3 74 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 109 277 (Polychromatic418967fa.accept_16_9_13_5_1_2238 73 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 109 277 (Polychromatic418967fa.accept_10_2_9_7_1_720 72 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 109 277 (accept_3_3 71 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 109 277 (Polychromatic418967fa.accept_15_10_4_7_1_3127 70 109
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 109 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 69 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 109 277 (accept_3_3 68 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 109 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 67 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 109 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 66 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 109 277 (accept_3_3 65 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 109 277 (Polychromatic418967fa.accept_13_12_5_4_1_3133 64 109 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 109 277
  (Polychromatic418967fa.accept_15_3_4_7_1_1352 63 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 109 277 (accept_3_3 62 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 109 277 (Polychromatic418967fa.accept_13_9_5_4_1_1591 61 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 109 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 60 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 109 277 (accept_3_3 59 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 109 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 58 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 109 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 57 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 109 277 (accept_3_3 56 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 109 277 (Polychromatic418967fa.accept_15_10_4_7_1_3127 55 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 109 277 (Polychromatic418967fa.accept_13_2_5_4_1_3926 54 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 109 277 (accept_3_3 53 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 109 277 (Polychromatic418967fa.accept_10_2_9_7_1_720 52 109
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 109 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 51 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 109 277 (accept_3_3 50 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 109 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 49 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 109 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 48 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 109 277 (accept_3_3 47 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 109 277 (Polychromatic418967fa.accept_17_12_7_5_1_8659 46 109 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 109 277
  (Polychromatic418967fa.accept_11_1_10_2_1_58 45 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 109 277 (accept_3_3 44 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 109 277 (Polychromatic418967fa.accept_17_9_7_5_1_1566 43 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 109 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 42 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 109 277 (accept_3_3 41 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 109 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 40 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 109 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 39 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 109 277 (accept_3_3 38 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 109 277 (Polychromatic418967fa.accept_27_10_1_7_1_16999 37 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 109 277 (Polychromatic418967fa.accept_13_10_5_4_1_3107 36 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 109 277 (accept_3_3 35 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 109 277 (Polychromatic418967fa.accept_11_1_10_2_1_58 34 109
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 109 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 33 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 109 277 (accept_3_3 32 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 109 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 31 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 109 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 30 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 109 277 (accept_3_3 29 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 109 277 (Polychromatic418967fa.accept_10_8_9_7_1_1118 28 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 109 277
  (Polychromatic418967fa.accept_13_1_5_4_1_463 27 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 109 277 (accept_3_3 26 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 109 277 (Polychromatic418967fa.accept_13_12_5_4_1_3133 25 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 109 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 24 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 109 277 (accept_3_3 23 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 109 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 22 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 109 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 21 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 109 277 (accept_3_3 20 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 109 277 (Polychromatic418967fa.accept_13_6_5_4_1_3924 19 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 109 277 (Polychromatic418967fa.accept_10_8_9_7_1_1118 18 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 109 277 (accept_3_3 17 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 109 277 (Polychromatic418967fa.accept_18_16_1_7_1_4083 16 109
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 109 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 15 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 109 277 (accept_3_3 14 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 109 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 13 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 109 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 12 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 109 277 (accept_3_3 11 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 109 277 (Polychromatic418967fa.accept_13_10_5_4_1_3107 10 109 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 109 277
  (Polychromatic418967fa.accept_13_9_5_4_1_1591 9 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 109 277 (accept_3_3 8 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  109 277 (Polychromatic418967fa.accept_19_7_14_11_1_4724 7 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 109 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 6 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 109 277 (accept_3_3 5 109 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 109 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 4 109 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 109 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 3 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 109 277 (accept_3_3 2 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  109 277 (Polychromatic418967fa.accept_11_1_10_2_1_58 1 109 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 109
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 108 277 (allA_succ_of_accept 107 108 277 (accept_3_3 107 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 108 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 106 108 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 108 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 105 108
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 108 277 (accept_3_3 104 108
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 108 277
  (Polychromatic418967fa.accept_11_4_9_2_1_259 103 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 102 108 277 (Polychromatic418967fa.accept_15_12_3_7_1_4123 102 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 108 277 (accept_3_3 101 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 100 108 277 (Polychromatic418967fa.accept_15_10_3_7_1_715 100 108 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 108 277
  (Polychromatic418967fa.accept_7_1_3_4_1_128 99 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 108 277 (accept_3_3 98 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 108 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 97 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 108 277 (Polychromatic418967fa.accept_17_11_6_5_1_3662 96 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 108 277 (accept_3_3 95 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 108 277 (Polychromatic418967fa.accept_15_4_3_7_1_713 94 108
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 108 277
  (Polychromatic418967fa.accept_19_17_13_11_1_2222 93 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 108 277 (accept_3_3 92 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 108 277 (Polychromatic418967fa.accept_14_7_10_11_1_8112 91 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 108 277 (Polychromatic418967fa.accept_7_6_3_4_1_294
  90 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 108 277 (accept_3_3 89
  108 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 108 277
  (Polychromatic418967fa.accept_16_8_12_5_1_200 88 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 87 108 277 (Polychromatic418967fa.accept_15_12_3_7_1_4123 87 108 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 108 277 (accept_3_3 86 108 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 85 108 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 85 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 108 277 (Polychromatic418967fa.accept_11_7_9_2_1_260
  84 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 108 277 (accept_3_3 83
  108 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 108 277
  (Polychromatic418967fa.accept_19_6_13_11_1_7495 82 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 108 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 81 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 108 277 (accept_3_3 80 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 108 277 (Polychromatic418967fa.accept_10_9_8_7_1_714 79 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 108 277
  (Polychromatic418967fa.accept_7_1_3_4_1_128 78 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 108 277 (accept_3_3 77 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 108 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 76 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 108 277 (Polychromatic418967fa.accept_10_5_8_7_1_2174 75 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 108 277 (accept_3_3 74 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 108 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 73 108 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 108 277
  (Polychromatic418967fa.accept_15_12_3_7_1_4123 72 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 108 277 (accept_3_3 71 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 108 277 (Polychromatic418967fa.accept_11_4_9_2_1_259 70 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 108 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 69 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 108 277 (accept_3_3 68 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 108 277 (Polychromatic418967fa.accept_20_7_8_17_1_1635 67 108 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 108 277
  (Polychromatic418967fa.accept_23_20_16_1_1_16998 66 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 108 277 (accept_3_3 65 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 108 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 64 108 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 108 277 (Polychromatic418967fa.accept_14_7_10_11_1_8112 63 108
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 108 277 (accept_3_3 62 108
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 108 277
  (Polychromatic418967fa.accept_23_15_16_1_1_16997 61 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 108 277 (Polychromatic418967fa.accept_19_3_13_11_1_2220 60 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 108 277 (accept_3_3 59 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 108 277 (Polychromatic418967fa.accept_16_10_12_5_1_2254 58 108
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 108 277
  (Polychromatic418967fa.accept_7_1_3_4_1_128 57 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 108 277 (accept_3_3 56 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 108 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 55 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 108 277 (Polychromatic418967fa.accept_17_3_6_5_1_8669 54 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 108 277 (accept_3_3 53 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 108 277 (Polychromatic418967fa.accept_16_4_12_5_1_2287 52 108
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 108 277
  (Polychromatic418967fa.accept_11_7_9_2_1_260 51 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 108 277 (accept_3_3 50 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 108 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 49 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 108 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 48 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 108 277 (accept_3_3 47 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 108 277 (Polychromatic418967fa.accept_25_21_8_2_1_16996 46 108 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 108 277
  (Polychromatic418967fa.accept_10_5_8_7_1_2174 45 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 108 277 (accept_3_3 44 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 108 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 43 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 108 277 (Polychromatic418967fa.accept_15_12_3_7_1_4123 42 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 108 277 (accept_3_3 41 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 108 277 (Polychromatic418967fa.accept_11_7_9_2_1_260 40 108
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 108 277
  (Polychromatic418967fa.accept_10_9_8_7_1_714 39 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 108 277 (accept_3_3 38 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 108 277 (Polychromatic418967fa.accept_11_4_9_2_1_259 37 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 108 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 36 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 108 277 (accept_3_3 35 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 108 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 34 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 108 277
  (Polychromatic418967fa.accept_8_1_4_5_1_48 33 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 108 277 (accept_3_3 32 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 108 277 (Polychromatic418967fa.accept_19_12_13_11_1_453 31 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 108 277 (Polychromatic418967fa.accept_20_10_8_17_1_12900 30 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 108 277 (accept_3_3 29 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 108 277 (Polychromatic418967fa.accept_17_11_6_5_1_3662 28 108
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 108 277
  (Polychromatic418967fa.accept_7_6_3_4_1_294 27 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 108 277 (accept_3_3 26 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 108 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 25 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 108 277 (Polychromatic418967fa.accept_16_8_12_5_1_200 24 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 108 277 (accept_3_3 23 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 108 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 22 108 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 108 277
  (Polychromatic418967fa.accept_14_7_10_11_1_8112 21 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 108 277 (accept_3_3 20 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 108 277 (Polychromatic418967fa.accept_10_9_8_7_1_714 19 108 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 108 277 (Polychromatic418967fa.accept_11_7_9_2_1_260 18 108
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 108 277 (accept_3_3 17 108
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 108 277
  (Polychromatic418967fa.accept_19_16_13_11_1_7679 16 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 108 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 15 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 108 277 (accept_3_3 14 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 108 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 13 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 108 277
  (Polychromatic418967fa.accept_15_12_3_7_1_4123 12 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 108 277 (accept_3_3 11 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 108 277 (Polychromatic418967fa.accept_15_10_3_7_1_715 10 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 108 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 9 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 108 277 (accept_3_3 8 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 108 277 (Polychromatic418967fa.accept_11_7_9_2_1_260 7 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 108 277
  (Polychromatic418967fa.accept_7_6_3_4_1_294 6 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 108 277 (accept_3_3 5 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  108 277 (Polychromatic418967fa.accept_11_4_9_2_1_259 4 108 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 108 277 (Polychromatic418967fa.accept_17_3_6_5_1_8669 3 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 108 277 (accept_3_3 2 108 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 108 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 1 108 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 108
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 107 277 (allA_of_3_1 107 107 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 106 277
  (allA_succ_of_accept 105 106 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 105 106 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 106 277 (accept_3_3 104 106 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 106 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 103 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 106 277
  (Polychromatic418967fa.accept_13_11_2_4_1_1590 102 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 106 277 (accept_3_3 101 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 106 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 100 106 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 106 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 99
  106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 106 277 (accept_3_3 98
  106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 106 277
  (Polychromatic418967fa.accept_11_9_7_2_1_1068 97 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 96 106 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 96 106 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 106 277 (accept_3_3 95 106 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 94 106 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 94 106 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 106 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 93
  106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 106 277 (accept_3_3 92
  106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 106 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 91 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 90 106 277 (Polychromatic418967fa.accept_13_12_2_4_1_3131 90 106 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 106 277 (accept_3_3 89 106 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 106 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 88 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 106 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 87 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 106 277 (accept_3_3 86 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 106 277 (Polychromatic418967fa.accept_15_10_1_7_1_5207 85 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 106 277 (Polychromatic418967fa.accept_13_6_2_4_1_923 84 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 106 277 (accept_3_3 83 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 106 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 82 106 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 106 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 81 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 106 277 (accept_3_3 80 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 106 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 106 277 (Polychromatic418967fa.accept_16_14_10_5_1_1393 78 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 106 277 (accept_3_3 77 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 106 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 76 106
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 106 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 75 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 106 277 (accept_3_3 74 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 106 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 73 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 106 277 (Polychromatic418967fa.accept_20_12_6_17_1_12861 72 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 106 277 (accept_3_3 71 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 106 277 (Polychromatic418967fa.accept_13_5_2_4_1_3955 70 106
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 106 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 69 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 106 277 (accept_3_3 68 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 106 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 106 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 66 106 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 106 277 (accept_3_3 65 106 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 106 277 (Polychromatic418967fa.accept_11_9_7_2_1_1068 64 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 106 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 106 277 (accept_3_3 62 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 106 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 61 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 106 277 (Polychromatic418967fa.accept_14_4_8_11_1_794 60 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 106 277 (accept_3_3 59 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 106 277 (Polychromatic418967fa.accept_13_6_2_4_1_923 58 106
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 106 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 106 277 (accept_3_3 56 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 106 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 106 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 54 106 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 106 277 (accept_3_3 53 106 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 106 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 52 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 106 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 106 277 (accept_3_3 50 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 106 277 (Polychromatic418967fa.accept_20_9_6_17_1_1654 49 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 106 277 (Polychromatic418967fa.accept_27_21_25_7_1_13258 48 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 106 277 (accept_3_3 47 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 106 277 (Polychromatic418967fa.accept_14_4_8_11_1_794 46 106
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 106 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 106 277 (accept_3_3 44 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 106 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 106 277 (Polychromatic418967fa.accept_11_9_7_2_1_1068 42 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 106 277 (accept_3_3 41 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 106 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 40 106 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 106 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 106 277 (accept_3_3 38 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 106 277 (Polychromatic418967fa.accept_13_11_2_4_1_1590 37 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 106 277 (Polychromatic418967fa.accept_15_6_1_7_1_4079 36 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 106 277 (accept_3_3 35 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 106 277 (Polychromatic418967fa.accept_21_13_1_4_1_11182 34 106
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 106 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 106 277 (accept_3_3 32 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 106 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 106 277 (Polychromatic418967fa.accept_16_14_10_5_1_1393 30 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 106 277 (accept_3_3 29 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 106 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 28 106
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 106 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 106 277 (accept_3_3 26 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 106 277 (Polychromatic418967fa.accept_13_12_2_4_1_3131 25 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 106 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 24 106 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 106 277 (accept_3_3 23 106 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 106 277 (Polychromatic418967fa.accept_18_4_16_7_1_1873 22 106 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 106 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 106 277 (accept_3_3 20 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 106 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 106 277 (Polychromatic418967fa.accept_13_5_2_4_1_3955 18 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 106 277 (accept_3_3 17 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 106 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 16 106
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 106 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 106 277 (accept_3_3 14 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 106 277 (Polychromatic418967fa.accept_10_3_6_7_1_2188 13 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 106 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 12 106 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 106 277 (accept_3_3 11 106 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 106 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 10 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 106 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 106 277 (accept_3_3 8 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  106 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 106 277 (Polychromatic418967fa.accept_13_6_2_4_1_923 6 106 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 106 277 (accept_3_3 5 106 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 106 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 4 106 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 106 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 3 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 106 277 (accept_3_3 2 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  106 277 (Polychromatic418967fa.accept_10_1_6_7_1_710 1 106 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 106
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 105 277 (allA_succ_of_accept 104 105 277 (accept_3_3 104 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 105 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 103 105 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 105 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 102 105
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 105 277 (accept_3_3 101 105
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 105 277
  (Polychromatic418967fa.accept_6_4_3_1_1_57 100 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 105 277 (Polychromatic418967fa.accept_12_3_9_1_1_290 99 105 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 105 277 (accept_3_3 98 105 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 97 105 277 (Polychromatic418967fa.accept_16_1_9_5_1_5443 97 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 105 277
  (Polychromatic418967fa.accept_13_5_1_4_1_3966 96 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 105 277 (accept_3_3 95 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 94 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 105 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 93 105 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 105 277 (accept_3_3 92 105 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 105 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 91 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 105 277
  (Polychromatic418967fa.accept_20_10_5_17_1_8556 90 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 105 277 (accept_3_3 89 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 105 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 105 277 (Polychromatic418967fa.accept_12_3_9_1_1_290 87 105
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 105 277 (accept_3_3 86 105
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 105 277
  (Polychromatic418967fa.accept_9_4_6_7_1_286 85 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 105 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 84 105 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 105 277 (accept_3_3 83 105 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 82 105 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 105 277 (Polychromatic418967fa.accept_11_4_6_2_1_51
  81 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 105 277 (accept_3_3 80
  105 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 105 277
  (Polychromatic418967fa.accept_19_3_10_11_1_7669 79 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 105 277 (Polychromatic418967fa.accept_10_8_5_7_1_358 78 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 105 277 (accept_3_3 77 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 105 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 105 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 75 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 105 277 (accept_3_3 74 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 105 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 73 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 105 277 (Polychromatic418967fa.accept_10_2_5_7_1_1124 72 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 105 277 (accept_3_3 71 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 70 105 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 105 277
  (Polychromatic418967fa.accept_19_12_10_11_1_10495 69 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 105 277 (accept_3_3 68 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 105 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 67 105 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 105 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 66 105 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 105 277 (accept_3_3 65 105 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 64
  105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 105 277
  (Polychromatic418967fa.accept_10_3_5_7_1_330 63 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 105 277 (accept_3_3 62 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 105 277 (Polychromatic418967fa.accept_16_13_9_5_1_3302 61 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 105 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 60 105 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 105 277 (accept_3_3 59 105 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 105 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 57 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 105 277 (accept_3_3 56 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 105 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 55 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 105 277 (Polychromatic418967fa.accept_25_4_5_2_1_16995 54 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 105 277 (accept_3_3 53 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 105 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 105 277
  (Polychromatic418967fa.accept_12_3_9_1_1_290 51 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 105 277 (accept_3_3 50 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 105 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 49 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 105 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 48 105 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 105 277 (accept_3_3 47 105 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 105 277
  (Polychromatic418967fa.accept_14_3_7_11_1_765 45 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 105 277 (accept_3_3 44 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 105 277 (Polychromatic418967fa.accept_10_3_5_7_1_330 43 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 105 277 (Polychromatic418967fa.accept_10_2_5_7_1_1124 42 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 105 277 (accept_3_3 41 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 105 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 105 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 39 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 105 277 (accept_3_3 38 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 105 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 37 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 105 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 36 105 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 105 277 (accept_3_3 35 105 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 105 277
  (Polychromatic418967fa.accept_10_3_5_7_1_330 33 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 105 277 (accept_3_3 32 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 105 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 31 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 105 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 30 105 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 105 277 (accept_3_3 29 105 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 105 277
  (Polychromatic418967fa.accept_12_3_9_1_1_290 27 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 105 277 (accept_3_3 26 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 105 277 (Polychromatic418967fa.accept_17_8_3_5_1_14680 25 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 105 277 (Polychromatic418967fa.accept_14_10_7_11_1_3015 24 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 105 277 (accept_3_3 23 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 105 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 105 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 21 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 105 277 (accept_3_3 20 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 105 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 19 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 105 277 (Polychromatic418967fa.accept_10_8_5_7_1_358 18 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 105 277 (accept_3_3 17 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 105 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 105 277
  (Polychromatic418967fa.accept_11_4_6_2_1_51 15 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 105 277 (accept_3_3 14 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 105 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 13 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 105 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 12 105 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 105 277 (accept_3_3 11 105 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 105 277
  (Polychromatic418967fa.accept_25_9_5_2_1_16994 9 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 105 277 (accept_3_3 8 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  105 277 (Polychromatic418967fa.accept_22_7_17_13_1_10962 7 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 105 277 (Polychromatic418967fa.accept_17_6_3_5_1_3657 6 105 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 105 277 (accept_3_3 5 105 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 105 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 105 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 105 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 3 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 105 277 (accept_3_3 2 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  105 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 1 105 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 105
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 104 277 (allA_of_3_1 104 104 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 103 277
  (allA_succ_of_accept 102 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 103 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 103 277 (accept_3_3 101 103 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 103 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 100 103 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 103 277
  (Polychromatic418967fa.accept_7_1_5_4_1_134 99 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 103 277 (accept_3_3 98 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 103 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 97 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 103 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 96 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 103 277 (accept_3_3 95 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 103 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 103 277
  (Polychromatic418967fa.accept_7_2_5_4_1_115 93 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 103 277 (accept_3_3 92 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 103 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 91 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 103 277 (accept_3_3 89 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 103 277 (Polychromatic418967fa.accept_19_12_8_11_1_7554 88 103 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 103 277
  (Polychromatic418967fa.accept_9_6_4_7_1_300 87 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 103 277 (accept_3_3 86 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 103 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 85 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 103 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 84 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 103 277 (accept_3_3 83 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 103 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 103 277
  (Polychromatic418967fa.accept_13_3_12_4_1_110 81 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 103 277 (accept_3_3 80 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 103 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 79 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 103 277 (accept_3_3 77 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 103 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 76 103 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 103 277
  (Polychromatic418967fa.accept_9_3_4_7_1_89 75 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 103 277 (accept_3_3 74 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 103 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 73 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 103 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 72 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 103 277 (accept_3_3 71 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 103 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 103 277
  (Polychromatic418967fa.accept_7_6_5_4_1_297 69 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 103 277 (accept_3_3 68 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 103 277 (Polychromatic418967fa.accept_13_2_12_4_1_943 67 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 103 277 (accept_3_3 65 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 103 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 64 103 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 103 277
  (Polychromatic418967fa.accept_13_11_12_4_1_3945 63 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 103 277 (accept_3_3 62 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 103 277 (Polychromatic418967fa.accept_11_6_4_2_1_599 61 103 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 103 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 60 103 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 103 277 (accept_3_3 59 103 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 58
  103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 103 277
  (Polychromatic418967fa.accept_7_1_5_4_1_134 57 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 103 277 (accept_3_3 56 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 103 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 55 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 103 277 (accept_3_3 53 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 103 277 (Polychromatic418967fa.accept_21_10_19_4_1_8121 52 103 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 103 277
  (Polychromatic418967fa.accept_7_2_5_4_1_115 51 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 103 277 (accept_3_3 50 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 103 277 (Polychromatic418967fa.accept_21_7_19_4_1_4956 49 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 103 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 48 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 103 277 (accept_3_3 47 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 103 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 103 277
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 45 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 103 277 (accept_3_3 44 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 103 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 43 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 103 277 (accept_3_3 41 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 103 277 (Polychromatic418967fa.accept_17_6_1_5_1_3552 40 103 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 103 277
  (Polychromatic418967fa.accept_9_3_4_7_1_89 39 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 103 277 (accept_3_3 38 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 103 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 37 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 103 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 36 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 103 277 (accept_3_3 35 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 103 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 103 277
  (Polychromatic418967fa.accept_9_6_4_7_1_300 33 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 103 277 (accept_3_3 32 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 103 277 (Polychromatic418967fa.accept_11_9_4_2_1_600 31 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 103 277 (accept_3_3 29 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 103 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 28 103 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 103 277
  (Polychromatic418967fa.accept_7_6_5_4_1_297 27 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 103 277 (accept_3_3 26 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 103 277 (Polychromatic418967fa.accept_10_5_3_7_1_1108 25 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 103 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 24 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 103 277 (accept_3_3 23 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 103 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 103 277
  (Polychromatic418967fa.accept_9_3_4_7_1_89 21 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 103 277 (accept_3_3 20 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 103 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 19 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 103 277 (accept_3_3 17 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 103 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 16 103 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 103 277
  (Polychromatic418967fa.accept_7_1_5_4_1_134 15 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 103 277 (accept_3_3 14 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 103 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 13 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 103 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 12 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 103 277 (accept_3_3 11 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 103 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 103 277
  (Polychromatic418967fa.accept_7_2_5_4_1_115 9 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 103 277 (accept_3_3 8 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  103 277 (Polychromatic418967fa.accept_13_7_12_4_1_450 7 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 103 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 103 277 (accept_3_3 5 103 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 103 277 (Polychromatic418967fa.accept_10_4_3_7_1_1110 4 103 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 103 277
  (Polychromatic418967fa.accept_9_3_4_7_1_89 3 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 103 277 (accept_3_3 2 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  103 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 1 103 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 103
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  102 277 (allA_succ_of_accept 101 102 277 (accept_3_3 101 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 102 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 100 102 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 102 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 102 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 102 277 (accept_3_3 98 102 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 102 277 (Polychromatic418967fa.accept_13_6_11_4_1_938
  97 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 102 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 96 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 102 277 (accept_3_3 95 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 102 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 94 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 102 277 (Polychromatic418967fa.accept_13_2_11_4_1_445 93 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 102 277 (accept_3_3 92 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 102 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 91 102 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 102 277
  (Polychromatic418967fa.accept_13_12_11_4_1_3111 90 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 102 277 (accept_3_3 89 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 102 277 (Polychromatic418967fa.accept_13_10_11_4_1_2248 88 102 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 102 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 87
  102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 102 277 (accept_3_3 86
  102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 102 277
  (Polychromatic418967fa.accept_9_4_3_7_1_296 85 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 102 277 (Polychromatic418967fa.accept_10_4_2_7_1_373 84 102 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 102 277 (accept_3_3 83 102 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 102 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 82 102 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 102 277
  (Polychromatic418967fa.accept_15_6_12_7_1_1360 81 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 102 277 (accept_3_3 80 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 102 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 102 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 78 102 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 102 277 (accept_3_3 77 102 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 102 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 76 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 102 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 75 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 102 277 (accept_3_3 74 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 102 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 73 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 102 277 (Polychromatic418967fa.accept_13_7_11_4_1_2247 72 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 102 277 (accept_3_3 71 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 102 277 (Polychromatic418967fa.accept_15_10_12_7_1_1358 70 102
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 102 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 69 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 102 277 (accept_3_3 68 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 102 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 102 277 (Polychromatic418967fa.accept_15_6_12_7_1_1360 66 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 102 277 (accept_3_3 65 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 102 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 64 102 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 102 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 102 277 (accept_3_3 62 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 102 277 (Polychromatic418967fa.accept_19_4_7_11_1_6056 61 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 102 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 60 102 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 102 277 (accept_3_3 59 102 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 102 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 58 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 102 277
  (Polychromatic418967fa.accept_14_1_4_11_1_3036 57 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 102 277 (accept_3_3 56 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 102 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 102 277 (Polychromatic418967fa.accept_10_4_2_7_1_373 54 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 102 277 (accept_3_3 53 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 102 277 (Polychromatic418967fa.accept_16_4_6_5_1_2245 52 102
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 102 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 102 277 (accept_3_3 50 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 102 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 49 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 102 277 (Polychromatic418967fa.accept_15_3_12_7_1_1346 48 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 102 277 (accept_3_3 47 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 102 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 46 102 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 102 277
  (Polychromatic418967fa.accept_10_5_2_7_1_345 45 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 102 277 (accept_3_3 44 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 102 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 102 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 42 102 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 102 277 (accept_3_3 41 102 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 102 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 40 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 102 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 102 277 (accept_3_3 38 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 102 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 37 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 102 277 (Polychromatic418967fa.accept_13_10_11_4_1_2248 36 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 102 277 (accept_3_3 35 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 102 277 (Polychromatic418967fa.accept_10_4_2_7_1_373 34 102
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 102 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 33 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 102 277 (accept_3_3 32 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 102 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 102 277 (Polychromatic418967fa.accept_21_9_18_4_1_4953 30 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 102 277 (accept_3_3 29 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 102 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 28 102 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 102 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 102 277 (accept_3_3 26 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 102 277 (Polychromatic418967fa.accept_10_5_2_7_1_345 25 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 102 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 24 102 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 102 277 (accept_3_3 23 102 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 102 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 22 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 102 277
  (Polychromatic418967fa.accept_13_8_11_4_1_1553 21 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 102 277 (accept_3_3 20 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 102 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 102 277 (Polychromatic418967fa.accept_15_3_12_7_1_1346 18 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 102 277 (accept_3_3 17 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 102 277 (Polychromatic418967fa.accept_22_16_14_13_1_10858 16
  102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 102 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 102 277 (accept_3_3 14 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 102 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 13 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 102 277 (Polychromatic418967fa.accept_11_1_3_2_1_1090 12 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 102 277 (accept_3_3 11 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 102 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 10 102 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 102 277
  (Polychromatic418967fa.accept_10_9_2_7_1_1096 9 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 102 277 (accept_3_3 8 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  102 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 102 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 6 102 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 102 277 (accept_3_3 5 102 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 102 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 4 102 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 102 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 3 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 102 277 (accept_3_3 2 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  102 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 1 102 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 102
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  101 277 (allA_of_3_1 101 101 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 100 277 (allA_succ_of_accept 99
  100 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 99 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 100 277 (accept_3_3 98 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 100 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 97 100 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 100 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 96 100 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 100 277 (accept_3_3 95 100 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 100 277 (Polychromatic418967fa.accept_9_4_1_7_1_293
  94 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 93 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 100 277 (accept_3_3 92 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 100 277 (Polychromatic418967fa.accept_11_3_1_2_1_1063 91 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 100 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 90 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 100 277 (accept_3_3 89 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 100 277 (Polychromatic418967fa.accept_16_8_4_5_1_4379 88 100 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 87 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 100 277 (accept_3_3 86 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 100 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 85 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 100 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 84 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 100 277 (accept_3_3 83 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 100 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 82 100 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 81 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 100 277 (accept_3_3 80 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 100 277 (Polychromatic418967fa.accept_14_9_2_11_1_780 79 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 100 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 78 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 100 277 (accept_3_3 77 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 100 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 76 100 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 75 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 100 277 (accept_3_3 74 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 100 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 73 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 100 277 (Polychromatic418967fa.accept_13_7_9_4_1_918 72 100 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 100 277 (accept_3_3 71 100 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 100 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 70 100
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 69 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 100 277 (accept_3_3 68 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 100 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 67 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 100 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 66 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 100 277 (accept_3_3 65 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 100 277 (Polychromatic418967fa.accept_15_4_10_7_1_1356 64 100 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 63 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 100 277 (accept_3_3 62 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 100 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 61 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 100 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 60 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 100 277 (accept_3_3 59 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 100 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 58 100 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 100 277 (accept_3_3 56 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 100 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 55 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 100 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 54 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 100 277 (accept_3_3 53 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 100 277 (Polychromatic418967fa.accept_19_14_5_11_1_7712 52 100 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 51 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 100 277 (accept_3_3 50 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 100 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 49 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 100 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 48 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 100 277 (accept_3_3 47 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 100 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 46 100 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 100 277 (accept_3_3 44 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 100 277 (Polychromatic418967fa.accept_11_10_1_2_1_1624 43 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 100 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 42 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 100 277 (accept_3_3 41 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 100 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 40 100 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 100 277 (accept_3_3 38 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 100 277 (Polychromatic418967fa.accept_14_9_2_11_1_780 37 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 100 277 (Polychromatic418967fa.accept_11_3_1_2_1_1063 36 100 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 100 277 (accept_3_3 35 100 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 100 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 34 100 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 100 277 (accept_3_3 32 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 100 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 31 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 100 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 30 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 100 277 (accept_3_3 29 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 100 277 (Polychromatic418967fa.accept_16_12_4_5_1_2273 28 100 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 100 277 (accept_3_3 26 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 100 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 25 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 100 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 24 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 100 277 (accept_3_3 23 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 100 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 22 100 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 100 277 (accept_3_3 20 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 100 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 19 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 100 277 (Polychromatic418967fa.accept_13_5_9_4_1_441 18 100 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 100 277 (accept_3_3 17 100 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 100 277 (Polychromatic418967fa.accept_15_1_10_7_1_4087 16 100
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 100 277 (accept_3_3 14 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 100 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 13 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 100 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 12 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 100 277 (accept_3_3 11 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 100 277 (Polychromatic418967fa.accept_11_10_1_2_1_1624 10 100 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 100 277 (accept_3_3 8 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  100 277 (Polychromatic418967fa.accept_13_7_9_4_1_918 7 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 100 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 6 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 100 277 (accept_3_3 5 100 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 100 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 4 100 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 100 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 100 277 (accept_3_3 2 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  100 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 1 100 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 100
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 99
  277 (allA_succ_of_accept 98 99 277 (accept_3_3 98 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 99 277 (Polychromatic418967fa.accept_19_2_4_11_1_7507 97 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 99 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 96 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 99 277 (accept_3_3 95 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 99 277
  (Polychromatic418967fa.accept_12_9_3_1_1_303 93 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 99 277 (accept_3_3 92 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91
  99 277 (Polychromatic418967fa.accept_15_1_9_7_1_3130 91 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 99 277 (accept_3_3 89 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 99 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 99 277
  (Polychromatic418967fa.accept_7_3_1_4_1_121 87 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 99 277 (accept_3_3 86 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85
  99 277 (Polychromatic418967fa.accept_22_19_11_13_1_10981 85 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 99 277 (Polychromatic418967fa.accept_24_12_3_13_1_16993 84 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 99 277 (accept_3_3 83 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 99 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 99 277
  (Polychromatic418967fa.accept_12_9_3_1_1_303 81 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 99 277 (accept_3_3 80 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79
  99 277 (Polychromatic418967fa.accept_19_3_4_11_1_469 79 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 99 277 (accept_3_3 77 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 99 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 99 277
  (Polychromatic418967fa.accept_7_5_1_4_1_122 75 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 99 277 (accept_3_3 74 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73
  99 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 73 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 99 277 (Polychromatic418967fa.accept_10_2_9_7_1_720 72 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 99 277 (accept_3_3 71 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 99 277
  (Polychromatic418967fa.accept_12_9_3_1_1_303 69 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 99 277 (accept_3_3 68 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67
  99 277 (Polychromatic418967fa.accept_20_7_19_17_1_2794 67 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 99 277 (accept_3_3 65 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 99 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 99 277
  (Polychromatic418967fa.accept_13_11_8_4_1_3950 63 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 99 277 (accept_3_3 62 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  99 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 61 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 99 277 (Polychromatic418967fa.accept_14_4_1_11_1_5026 60 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 99 277 (accept_3_3 59 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 99 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 99 277
  (Polychromatic418967fa.accept_12_9_3_1_1_303 57 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 99 277 (accept_3_3 56 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  99 277 (Polychromatic418967fa.accept_19_17_4_11_1_4731 55 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 99 277 (accept_3_3 53 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 99 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 99 277
  (Polychromatic418967fa.accept_13_12_8_4_1_3099 51 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 99 277 (accept_3_3 50 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  99 277 (Polychromatic418967fa.accept_13_10_8_4_1_3098 49 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 99 277 (Polychromatic418967fa.accept_10_8_9_7_1_1118 48 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 99 277 (accept_3_3 47 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 99 277
  (Polychromatic418967fa.accept_7_3_1_4_1_121 45 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 99 277 (accept_3_3 44 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  99 277 (Polychromatic418967fa.accept_15_13_9_7_1_2194 43 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 99 277 (accept_3_3 41 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 99 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 99 277
  (Polychromatic418967fa.accept_18_3_9_7_1_1839 39 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 99 277 (accept_3_3 38 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  99 277 (Polychromatic418967fa.accept_13_11_8_4_1_3950 37 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 99 277 (Polychromatic418967fa.accept_13_10_8_4_1_3098 36 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 99 277 (accept_3_3 35 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 99 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 99 277
  (Polychromatic418967fa.accept_7_5_1_4_1_122 33 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 99 277 (accept_3_3 32 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  99 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 31 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 99 277 (accept_3_3 29 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 99 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 99 277
  (Polychromatic418967fa.accept_17_10_14_5_1_11167 27 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 99 277 (accept_3_3 26 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 99 277 (Polychromatic418967fa.accept_13_12_8_4_1_3099 25 99 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 99 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 24 99 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 99 277 (accept_3_3 23 99 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22
  99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 99 277
  (Polychromatic418967fa.accept_12_9_3_1_1_303 21 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 99 277 (accept_3_3 20 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  99 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 19 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 99 277 (accept_3_3 17 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 99 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 99 277
  (Polychromatic418967fa.accept_19_15_4_11_1_7652 15 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 99 277 (accept_3_3 14 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  99 277 (Polychromatic418967fa.accept_15_13_9_7_1_2194 13 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 99 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 12 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 99 277 (accept_3_3 11 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 99 277
  (Polychromatic418967fa.accept_12_9_3_1_1_303 9 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 99 277 (accept_3_3 8 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 99
  277 (Polychromatic418967fa.accept_19_7_4_11_1_3414 7 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 99 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 99 277 (accept_3_3 5 99 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 99 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 99 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 99 277
  (Polychromatic418967fa.accept_7_3_1_4_1_121 3 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 99 277 (accept_3_3 2 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 99
  277 (Polychromatic418967fa.accept_15_1_9_7_1_3130 1 99 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 99
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 98
  277 (allA_of_3_1 98 98 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 97 277 (allA_succ_of_accept 96 97 277
  (Polychromatic418967fa.accept_7_5_6_4_1_117 96 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 97 277 (accept_3_3 95 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94
  97 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 94 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 97 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 93 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 97 277 (accept_3_3 92 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 97 277 (Polychromatic418967fa.accept_19_15_2_11_1_15717 91 97 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 97 277
  (Polychromatic418967fa.accept_21_6_13_4_1_6521 90 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 97 277 (accept_3_3 89 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88
  97 277 (Polychromatic418967fa.accept_13_10_6_4_1_1583 88 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 97 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 87 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 97 277 (accept_3_3 86 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 97 277 (Polychromatic418967fa.accept_13_7_6_4_1_933 85 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 97 277
  (Polychromatic418967fa.accept_8_4_1_5_1_186 84 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 97 277 (accept_3_3 83 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82
  97 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 82 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 97 277 (Polychromatic418967fa.accept_11_4_9_2_1_259 81 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 97 277 (accept_3_3 80 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 97 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 79 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 97 277
  (Polychromatic418967fa.accept_17_10_12_5_1_6028 78 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 97 277 (accept_3_3 77 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76
  97 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 76 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 97 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 75 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 97 277 (accept_3_3 74 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 97 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 73 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 97 277
  (Polychromatic418967fa.accept_7_2_6_4_1_29 72 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 97 277 (accept_3_3 71 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  97 277 (Polychromatic418967fa.accept_11_4_9_2_1_259 70 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 97 277 (Polychromatic418967fa.accept_21_6_13_4_1_6521 69 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 97 277 (accept_3_3 68 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 97 277 (Polychromatic418967fa.accept_13_2_6_4_1_1593 67 97 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 97 277
  (Polychromatic418967fa.accept_7_3_6_4_1_30 66 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 97 277 (accept_3_3 65 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  97 277 (Polychromatic418967fa.accept_21_1_13_4_1_11180 64 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 97 277 (Polychromatic418967fa.accept_13_11_6_4_1_3121 63 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 97 277 (accept_3_3 62 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 97 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 61 97 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 97 277
  (Polychromatic418967fa.accept_8_4_1_5_1_186 60 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 97 277 (accept_3_3 59 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  97 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 58 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 97 277 (Polychromatic418967fa.accept_13_5_6_4_1_1582 57 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 97 277 (accept_3_3 56 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 97 277 (Polychromatic418967fa.accept_22_11_9_13_1_10928 55 97 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 97 277
  (Polychromatic418967fa.accept_7_5_6_4_1_117 54 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 97 277 (accept_3_3 53 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  97 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 52 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 97 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 51 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 97 277 (accept_3_3 50 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 97 277 (Polychromatic418967fa.accept_13_10_6_4_1_1583 49 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 97 277
  (Polychromatic418967fa.accept_11_4_9_2_1_259 48 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 97 277 (accept_3_3 47 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  97 277 (Polychromatic418967fa.accept_13_7_6_4_1_933 46 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 97 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 45 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 97 277 (accept_3_3 44 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 97 277 (Polychromatic418967fa.accept_17_9_12_5_1_219 43 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 97 277
  (Polychromatic418967fa.accept_17_8_12_5_1_1577 42 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 97 277 (accept_3_3 41 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  97 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 40 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 97 277 (Polychromatic418967fa.accept_21_18_13_4_1_14089 39 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 97 277 (accept_3_3 38 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 97 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 37 97 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 97 277
  (Polychromatic418967fa.accept_8_4_1_5_1_186 36 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 97 277 (accept_3_3 35 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  97 277 (Polychromatic418967fa.accept_19_15_2_11_1_15717 34 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 97 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 33 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 97 277 (accept_3_3 32 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 97 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 31 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 97 277
  (Polychromatic418967fa.accept_7_2_6_4_1_29 30 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 97 277 (accept_3_3 29 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  97 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 28 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 97 277 (Polychromatic418967fa.accept_17_10_12_5_1_6028 27 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 97 277 (accept_3_3 26 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 97 277 (Polychromatic418967fa.accept_16_9_1_5_1_2282 25 97 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 97 277
  (Polychromatic418967fa.accept_7_3_6_4_1_30 24 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 97 277 (accept_3_3 23 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  97 277 (Polychromatic418967fa.accept_13_9_6_4_1_2243 22 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 97 277 (Polychromatic418967fa.accept_22_21_9_13_1_12497 21 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 97 277 (accept_3_3 20 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 97 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 19 97 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 97 277
  (Polychromatic418967fa.accept_11_7_9_2_1_260 18 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 97 277 (accept_3_3 17 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  97 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 16 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 97 277 (Polychromatic418967fa.accept_11_4_9_2_1_259 15 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 97 277 (accept_3_3 14 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 97 277 (Polychromatic418967fa.accept_16_13_1_5_1_5469 13 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 97 277
  (Polychromatic418967fa.accept_7_5_6_4_1_117 12 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 97 277 (accept_3_3 11 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  97 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 10 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 97 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 9 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 97 277 (accept_3_3 8 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 97 277 (Polychromatic418967fa.accept_11_7_9_2_1_260 7 97 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 97 277
  (Polychromatic418967fa.accept_16_6_1_5_1_2242 6 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 97 277 (accept_3_3 5 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 97
  277 (Polychromatic418967fa.accept_8_4_1_5_1_186 4 97 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 97 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 3 97 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 97 277 (accept_3_3 2 97 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 97 277 (Polychromatic418967fa.accept_21_1_13_4_1_11180 1 97 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 97
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 96 277
  (allA_succ_of_accept 95 96 277 (accept_3_3 95 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94
  96 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 94 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 96 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 93 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 96 277 (accept_3_3 92 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 96 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 91 96 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 96 277
  (Polychromatic418967fa.accept_7_6_5_4_1_297 90 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 96 277 (accept_3_3 89 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88
  96 277 (Polychromatic418967fa.accept_13_10_5_4_1_3107 88 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 96 277 (Polychromatic418967fa.accept_13_9_5_4_1_1591 87 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 96 277 (accept_3_3 86 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 96 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 85 96 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 96 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 84 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 96 277 (accept_3_3 83 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82
  96 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 82 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 96 277 (Polychromatic418967fa.accept_10_1_6_7_1_710 81 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 96 277 (accept_3_3 80 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 96 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 79 96 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 96 277
  (Polychromatic418967fa.accept_7_1_5_4_1_134 78 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 96 277 (accept_3_3 77 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76
  96 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 76 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 96 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 75 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 96 277 (accept_3_3 74 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 96 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 73 96 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 96 277
  (Polychromatic418967fa.accept_7_2_5_4_1_115 72 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 96 277 (accept_3_3 71 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  96 277 (Polychromatic418967fa.accept_21_7_12_4_1_6493 70 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 96 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 69 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 96 277 (accept_3_3 68 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 96 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 67 96 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 96 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 66 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 96 277 (accept_3_3 65 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  96 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 64 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 96 277 (Polychromatic418967fa.accept_10_3_6_7_1_2188 63 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 96 277 (accept_3_3 62 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 96 277 (Polychromatic418967fa.accept_10_1_6_7_1_710 61 96 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 96 277
  (Polychromatic418967fa.accept_11_5_8_2_1_588 60 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 96 277 (accept_3_3 59 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  96 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 58 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 96 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 57 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 96 277 (accept_3_3 56 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 96 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 55 96 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 96 277
  (Polychromatic418967fa.accept_13_2_5_4_1_3926 54 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 96 277 (accept_3_3 53 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  96 277 (Polychromatic418967fa.accept_27_25_15_7_1_11367 52 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 96 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 51 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 96 277 (accept_3_3 50 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 96 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 49 96 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 96 277
  (Polychromatic418967fa.accept_7_6_5_4_1_297 48 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 96 277 (accept_3_3 47 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  96 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 46 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 96 277 (Polychromatic418967fa.accept_13_6_5_4_1_3924 45 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 96 277 (accept_3_3 44 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 96 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 43 96 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 96 277
  (Polychromatic418967fa.accept_15_12_6_7_1_1353 42 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 96 277 (accept_3_3 41 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  96 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 40 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 96 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 39 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 96 277 (accept_3_3 38 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 96 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 37 96 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 96 277
  (Polychromatic418967fa.accept_7_1_5_4_1_134 36 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 96 277 (accept_3_3 35 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  96 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 34 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 96 277 (Polychromatic418967fa.accept_10_3_6_7_1_2188 33 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 96 277 (accept_3_3 32 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 96 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 31 96 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 96 277
  (Polychromatic418967fa.accept_7_2_5_4_1_115 30 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 96 277 (accept_3_3 29 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  96 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 28 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 96 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 27 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 96 277 (accept_3_3 26 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 96 277 (Polychromatic418967fa.accept_13_12_5_4_1_3133 25 96 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 96 277
  (Polychromatic418967fa.accept_17_7_11_5_1_3539 24 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 96 277 (accept_3_3 23 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  96 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 22 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 96 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 21 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 96 277 (accept_3_3 20 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 96 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 19 96 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 96 277
  (Polychromatic418967fa.accept_19_18_1_11_1_10478 18 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 96 277 (accept_3_3 17 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 96 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 16 96 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 96 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 15 96 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 96 277 (accept_3_3 14 96 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 96 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 13
  96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 96 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 12 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 96 277 (accept_3_3 11 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  96 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 10 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 96 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 9 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 96 277 (accept_3_3 8 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 96 277 (Polychromatic418967fa.accept_17_7_11_5_1_3539 7 96 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 96 277
  (Polychromatic418967fa.accept_7_6_5_4_1_297 6 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 96 277 (accept_3_3 5 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 96
  277 (Polychromatic418967fa.accept_9_4_6_7_1_286 4 96 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 96 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 3 96 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 96 277 (accept_3_3 2 96 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 96 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 1 96 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 96
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 95 277
  (allA_of_3_1 95 95 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 94 277 (allA_succ_of_accept 93 94 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 93 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 94 277 (accept_3_3 92 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91
  94 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 91 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 94 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 90 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 94 277 (accept_3_3 89 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 94 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 88 94 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 94 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 87 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 94 277 (accept_3_3 86 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85
  94 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 85 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 94 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 84 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 94 277 (accept_3_3 83 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 94 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 82 94 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 94 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 81 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 94 277 (accept_3_3 80 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79
  94 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 94 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 78 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 94 277 (accept_3_3 77 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 94 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 76 94 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 94 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 75 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 94 277 (accept_3_3 74 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73
  94 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 73 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 94 277 (Polychromatic418967fa.accept_10_2_4_7_1_352 72 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 94 277 (accept_3_3 71 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 94 277 (Polychromatic418967fa.accept_11_4_6_2_1_51 70 94 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 94 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 69 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 94 277 (accept_3_3 68 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67
  94 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 94 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 66 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 94 277 (accept_3_3 65 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 94 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 64 94 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 94 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 94 277 (accept_3_3 62 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  94 277 (Polychromatic418967fa.accept_10_1_4_7_1_374 61 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 94 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 60 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 94 277 (accept_3_3 59 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 94 277 (Polychromatic418967fa.accept_16_10_14_5_1_5496 58 94 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 94 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 94 277 (accept_3_3 56 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  94 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 94 277 (Polychromatic418967fa.accept_23_8_2_1_1_15491 54 94 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 94 277 (accept_3_3 53 94 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 94 277 (Polychromatic418967fa.accept_10_2_4_7_1_352 52 94 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 94 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 94 277 (accept_3_3 50 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  94 277 (Polychromatic418967fa.accept_14_7_10_11_1_8112 49 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 94 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 48 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 94 277 (accept_3_3 47 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 94 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 46 94 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 94 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 94 277 (accept_3_3 44 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  94 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 94 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 42 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 94 277 (accept_3_3 41 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 94 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 40 94 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 94 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 94 277 (accept_3_3 38 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  94 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 37 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 94 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 36 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 94 277 (accept_3_3 35 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 94 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 34 94 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 94 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 94 277 (accept_3_3 32 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  94 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 94 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 30 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 94 277 (accept_3_3 29 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 94 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 28 94 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 94 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 94 277 (accept_3_3 26 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  94 277 (Polychromatic418967fa.accept_13_12_3_4_1_928 25 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 94 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 24 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 94 277 (accept_3_3 23 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 94 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 22 94 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 94 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 94 277 (accept_3_3 20 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  94 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 94 277 (Polychromatic418967fa.accept_15_3_4_7_1_1352 18 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 94 277 (accept_3_3 17 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 94 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 16 94 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 94 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 94 277 (accept_3_3 14 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  94 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 13 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 94 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 12 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 94 277 (accept_3_3 11 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 94 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 10 94 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 94 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 94 277 (accept_3_3 8 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 94
  277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 94 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 6 94 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 94 277 (accept_3_3 5 94 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 94 277 (Polychromatic418967fa.accept_11_4_6_2_1_51 4 94 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 94 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 94
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 94 277 (accept_3_3 2 94 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 94 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 1
  94 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 94
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 93 277
  (allA_succ_of_accept 92 93 277 (accept_3_3 92 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91
  93 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 91 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 93 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 90 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 93 277 (accept_3_3 89 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 93 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 93 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 93 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 87 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 93 277 (accept_3_3 86 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85
  93 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 85 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 93 277 (Polychromatic418967fa.accept_10_4_3_7_1_1110 84 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 93 277 (accept_3_3 83 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 93 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 82 93 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 93 277
  (Polychromatic418967fa.accept_16_1_13_5_1_2280 81 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 93 277 (accept_3_3 80 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79
  93 277 (Polychromatic418967fa.accept_15_4_3_7_1_713 79 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 93 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 78 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 93 277 (accept_3_3 77 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 93 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 93 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 93 277
  (Polychromatic418967fa.accept_7_5_2_4_1_126 75 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 93 277 (accept_3_3 74 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73
  93 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 73 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 93 277 (Polychromatic418967fa.accept_14_2_9_11_1_3054 72 93 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 93 277 (accept_3_3 71 93 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 93 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 70 93 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 93 277
  (Polychromatic418967fa.accept_7_6_2_4_1_291 69 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 93 277 (accept_3_3 68 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67
  93 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 67 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 93 277 (Polychromatic418967fa.accept_10_6_3_7_1_2197 66 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 93 277 (accept_3_3 65 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 93 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 93 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 93 277
  (Polychromatic418967fa.accept_11_8_5_2_1_1629 63 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 93 277 (accept_3_3 62 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  93 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 61 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 93 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 60 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 93 277 (accept_3_3 59 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 93 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 93 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 93 277
  (Polychromatic418967fa.accept_13_5_2_4_1_3955 57 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 93 277 (accept_3_3 56 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  93 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 55 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 93 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 54 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 93 277 (accept_3_3 53 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 93 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 93 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 93 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 51 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 93 277 (accept_3_3 50 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  93 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 49 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 93 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 48 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 93 277 (accept_3_3 47 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 93 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 93 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 93 277
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 45 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 93 277 (accept_3_3 44 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  93 277 (Polychromatic418967fa.accept_19_5_17_11_1_2225 43 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 93 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 42 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 93 277 (accept_3_3 41 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 93 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 93 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 93 277
  (Polychromatic418967fa.accept_12_3_9_1_1_290 39 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 93 277 (accept_3_3 38 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  93 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 37 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 93 277 (Polychromatic418967fa.accept_10_6_3_7_1_2197 36 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 93 277 (accept_3_3 35 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 93 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 93 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 93 277
  (Polychromatic418967fa.accept_7_5_2_4_1_126 33 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 93 277 (accept_3_3 32 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  93 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 31 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 93 277 (Polychromatic418967fa.accept_11_8_5_2_1_1629 30 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 93 277 (accept_3_3 29 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 93 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 93 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 93 277
  (Polychromatic418967fa.accept_7_6_2_4_1_291 27 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 93 277 (accept_3_3 26 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  93 277 (Polychromatic418967fa.accept_10_5_3_7_1_1108 25 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 93 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 24 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 93 277 (accept_3_3 23 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 93 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 93 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 93 277
  (Polychromatic418967fa.accept_25_21_18_2_1_16992 21 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 93 277 (accept_3_3 20 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 93 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 19 93 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 93 277 (Polychromatic418967fa.accept_13_5_2_4_1_3955 18 93 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 93 277 (accept_3_3 17 93 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 93 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16
  93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 93 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 15 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 93 277 (accept_3_3 14 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  93 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 13 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 93 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 12 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 93 277 (accept_3_3 11 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 93 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 93 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 93 277
  (Polychromatic418967fa.accept_16_9_13_5_1_2238 9 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 93 277 (accept_3_3 8 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 93
  277 (Polychromatic418967fa.accept_24_7_21_13_1_13668 7 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 93 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 6 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 93 277 (accept_3_3 5 93 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 93 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 93 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 93 277
  (Polychromatic418967fa.accept_12_3_9_1_1_290 3 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 93 277 (accept_3_3 2 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 93
  277 (Polychromatic418967fa.accept_9_1_3_7_1_6 1 93 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 93 277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 92 277 (allA_of_3_1 92 92 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 91 277
  (allA_succ_of_accept 90 91 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 91 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 91 277 (accept_3_3 89 91 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 91 277 (Polychromatic418967fa.accept_14_4_7_11_1_790 88 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 91 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 87
  91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 91 277 (accept_3_3 86 91
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 91 277
  (Polychromatic418967fa.accept_9_4_1_7_1_293 85 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 91 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 84 91 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 91 277 (accept_3_3 83 91 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 91 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 91 277 (Polychromatic418967fa.accept_15_6_1_7_1_4079
  81 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 91 277 (accept_3_3 80
  91 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 91 277
  (Polychromatic418967fa.accept_17_11_6_5_1_3662 79 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 91 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 91 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 91 277 (accept_3_3 77 91 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 91 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 76 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 91 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 75
  91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 91 277 (accept_3_3 74 91
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 91 277
  (Polychromatic418967fa.accept_14_3_7_11_1_765 73 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 91 277 (Polychromatic418967fa.accept_16_8_11_5_1_3319 72 91 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 91 277 (accept_3_3 71 91 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 91 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 91 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 69
  91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 91 277 (accept_3_3 68 91
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 91 277
  (Polychromatic418967fa.accept_9_4_1_7_1_293 67 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 91 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 91 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 91 277 (accept_3_3 65 91 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 91 277 (Polychromatic418967fa.accept_10_4_1_7_1_371 64 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 91 277
  (Polychromatic418967fa.accept_19_6_15_11_1_4738 63 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 91 277 (accept_3_3 62 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  91 277 (Polychromatic418967fa.accept_19_4_15_11_1_7498 61 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 91 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 60 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 91 277 (accept_3_3 59 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 91 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 91 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 91 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 57 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 91 277 (accept_3_3 56 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  91 277 (Polychromatic418967fa.accept_15_10_1_7_1_5207 55 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 91 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 91 277 (accept_3_3 53 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 91 277 (Polychromatic418967fa.accept_14_10_7_11_1_3015 52 91 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 91 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 51 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 91 277 (accept_3_3 50 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  91 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 49 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 91 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 48 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 91 277 (accept_3_3 47 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 91 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 91 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 91 277
  (Polychromatic418967fa.accept_11_1_3_2_1_1090 45 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 91 277 (accept_3_3 44 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  91 277 (Polychromatic418967fa.accept_19_5_15_11_1_7568 43 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 91 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 91 277 (accept_3_3 41 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 91 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 40 91 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 91 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 39 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 91 277 (accept_3_3 38 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  91 277 (Polychromatic418967fa.accept_17_3_6_5_1_8669 37 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 91 277 (Polychromatic418967fa.accept_10_6_1_7_1_342 36 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 91 277 (accept_3_3 35 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 91 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 91 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 91 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 33 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 91 277 (accept_3_3 32 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  91 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 31 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 91 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 91 277 (accept_3_3 29 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 91 277 (Polychromatic418967fa.accept_17_11_6_5_1_3662 28 91 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 91 277
  (Polychromatic418967fa.accept_21_6_7_4_1_4993 27 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 91 277 (accept_3_3 26 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  91 277 (Polychromatic418967fa.accept_15_10_1_7_1_5207 25 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 91 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 24 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 91 277 (accept_3_3 23 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 91 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 91 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 91 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 21 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 91 277 (accept_3_3 20 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  91 277 (Polychromatic418967fa.accept_21_19_7_4_1_4994 19 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 91 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 91 277 (accept_3_3 17 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 91 277 (Polychromatic418967fa.accept_10_6_1_7_1_342 16 91 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 91 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 15 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 91 277 (accept_3_3 14 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  91 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 13 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 91 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 12 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 91 277 (accept_3_3 11 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 91 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 91 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 91 277
  (Polychromatic418967fa.accept_15_9_1_7_1_1350 9 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 91 277 (accept_3_3 8 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 91
  277 (Polychromatic418967fa.accept_16_7_11_5_1_4402 7 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 91 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 91 277 (accept_3_3 5 91 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 91 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 4 91 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 91 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 3 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 91 277 (accept_3_3 2 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 91
  277 (Polychromatic418967fa.accept_11_1_3_2_1_1090 1 91 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 91
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 90 277
  (allA_succ_of_accept 89 90 277 (accept_3_3 89 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88
  90 277 (Polychromatic418967fa.accept_20_8_10_17_1_12884 88 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 90 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 90 277 (accept_3_3 86 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 90 277 (Polychromatic418967fa.accept_13_7_12_4_1_450 85 90 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 90 277
  (Polychromatic418967fa.accept_22_18_2_13_1_12495 84 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 90 277 (accept_3_3 83 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 90 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 82 90 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 90 277 (Polychromatic418967fa.accept_13_3_12_4_1_110 81 90 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 90 277 (accept_3_3 80 90 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 90 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 79
  90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 90 277
  (Polychromatic418967fa.accept_16_14_10_5_1_1393 78 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 90 277 (accept_3_3 77 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76
  90 277 (Polychromatic418967fa.accept_13_11_12_4_1_3945 76 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 90 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 90 277 (accept_3_3 74 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 90 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 73 90 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 90 277
  (Polychromatic418967fa.accept_7_2_6_4_1_29 72 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 90 277 (accept_3_3 71 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  90 277 (Polychromatic418967fa.accept_13_5_12_4_1_449 70 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 90 277 (Polychromatic418967fa.accept_20_9_10_17_1_14163 69 90 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 90 277 (accept_3_3 68 90 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 90 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 90 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 90 277
  (Polychromatic418967fa.accept_7_3_6_4_1_30 66 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 90 277 (accept_3_3 65 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  90 277 (Polychromatic418967fa.accept_19_7_14_11_1_4724 64 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 90 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 90 277 (accept_3_3 62 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 90 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 61 90 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 90 277
  (Polychromatic418967fa.accept_13_8_12_4_1_4858 60 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 90 277 (accept_3_3 59 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  90 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 58 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 90 277 (Polychromatic418967fa.accept_13_5_12_4_1_449 57 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 90 277 (accept_3_3 56 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 90 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 90 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 90 277
  (Polychromatic418967fa.accept_7_5_6_4_1_117 54 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 90 277 (accept_3_3 53 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  90 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 52 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 90 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 90 277 (accept_3_3 50 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 90 277 (Polychromatic418967fa.accept_20_9_10_17_1_14163 49 90 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 90 277
  (Polychromatic418967fa.accept_20_8_10_17_1_12884 48 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 90 277 (accept_3_3 47 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 90 277 (Polychromatic418967fa.accept_13_7_12_4_1_450 46 90 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 90 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 45 90 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 90 277 (accept_3_3 44 90 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 90 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 43
  90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 90 277
  (Polychromatic418967fa.accept_13_3_12_4_1_110 42 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 90 277 (accept_3_3 41 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  90 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 40 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 90 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 90 277 (accept_3_3 38 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 90 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 37 90 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 90 277
  (Polychromatic418967fa.accept_19_17_14_11_1_10483 36 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 90 277 (accept_3_3 35 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 90 277 (Polychromatic418967fa.accept_13_8_12_4_1_4858 34 90 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 90 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 33 90 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 90 277 (accept_3_3 32 90 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 90 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 31
  90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 90 277
  (Polychromatic418967fa.accept_7_2_6_4_1_29 30 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 90 277 (accept_3_3 29 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  90 277 (Polychromatic418967fa.accept_13_2_12_4_1_943 28 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 90 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 90 277 (accept_3_3 26 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 90 277 (Polychromatic418967fa.accept_19_6_14_11_1_7565 25 90 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 90 277
  (Polychromatic418967fa.accept_7_3_6_4_1_30 24 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 90 277 (accept_3_3 23 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  90 277 (Polychromatic418967fa.accept_19_3_14_11_1_2214 22 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 90 277 (Polychromatic418967fa.accept_13_8_12_4_1_4858 21 90 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 90 277 (accept_3_3 20 90 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 90 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 90 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 90 277
  (Polychromatic418967fa.accept_13_5_12_4_1_449 18 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 90 277 (accept_3_3 17 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  90 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 16 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 90 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 90 277 (accept_3_3 14 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 90 277 (Polychromatic418967fa.accept_16_13_10_5_1_2278 13 90 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 90 277
  (Polychromatic418967fa.accept_7_5_6_4_1_117 12 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 90 277 (accept_3_3 11 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  90 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 10 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 90 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 9 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 90 277 (accept_3_3 8 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 90 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 90 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 90 277
  (Polychromatic418967fa.accept_19_6_14_11_1_7565 6 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 90 277 (accept_3_3 5 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 90
  277 (Polychromatic418967fa.accept_22_4_2_13_1_13940 4 90 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 90 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 90 277 (accept_3_3 2 90 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 90 277 (Polychromatic418967fa.accept_20_1_10_17_1_8598 1 90 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 90
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 89 277
  (allA_of_3_1 89 89 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 88 277 (allA_succ_of_accept 87 88 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 87 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 88 277 (accept_3_3 86 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85
  88 277 (Polychromatic418967fa.accept_10_5_8_7_1_2174 85 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 88 277 (Polychromatic418967fa.accept_13_6_10_4_1_957 84 88 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 88 277 (accept_3_3 83 88 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 88 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 82 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 88 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 81 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 88 277 (accept_3_3 80 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79
  88 277 (Polychromatic418967fa.accept_10_9_8_7_1_714 79 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 88 277 (Polychromatic418967fa.accept_14_8_4_11_1_3035 78 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 88 277 (accept_3_3 77 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 88 277 (Polychromatic418967fa.accept_13_11_10_4_1_1565 76 88
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 88 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 75 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 88 277 (accept_3_3 74 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73
  88 277 (Polychromatic418967fa.accept_13_8_10_4_1_2270 73 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 88 277 (Polychromatic418967fa.accept_13_7_10_4_1_919 72 88 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 88 277 (accept_3_3 71 88 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 88 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 70 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 88 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 69 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 88 277 (accept_3_3 68 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67
  88 277 (Polychromatic418967fa.accept_16_3_8_5_1_6790 67 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 88 277 (Polychromatic418967fa.accept_13_1_10_4_1_954 66 88 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 88 277 (accept_3_3 65 88 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 88 277 (Polychromatic418967fa.accept_14_8_4_11_1_3035 64 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 88 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 63 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 88 277 (accept_3_3 62 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  88 277 (Polychromatic418967fa.accept_16_13_8_5_1_3298 61 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 88 277 (Polychromatic418967fa.accept_13_8_10_4_1_2270 60 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 88 277 (accept_3_3 59 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 88 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 58 88
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 88 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 88 277 (accept_3_3 56 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  88 277 (Polychromatic418967fa.accept_10_5_8_7_1_2174 55 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 88 277 (Polychromatic418967fa.accept_15_9_13_7_1_1361 54 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 88 277 (accept_3_3 53 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 88 277 (Polychromatic418967fa.accept_16_4_8_5_1_3317 52 88 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 88 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 51 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 88 277 (accept_3_3 50 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  88 277 (Polychromatic418967fa.accept_10_9_8_7_1_714 49 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 88 277 (Polychromatic418967fa.accept_19_10_12_11_1_7622 48 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 88 277 (accept_3_3 47 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 88 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 46 88
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 88 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 88 277 (accept_3_3 44 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  88 277 (Polychromatic418967fa.accept_14_1_4_11_1_3036 43 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 88 277 (Polychromatic418967fa.accept_17_8_3_5_1_14680 42 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 88 277 (accept_3_3 41 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 88 277 (Polychromatic418967fa.accept_13_1_10_4_1_954 40 88 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 88 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 88 277 (accept_3_3 38 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  88 277 (Polychromatic418967fa.accept_13_11_10_4_1_1565 37 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 88 277 (Polychromatic418967fa.accept_14_8_4_11_1_3035 36 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 88 277 (accept_3_3 35 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 88 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 34 88
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 88 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 88 277 (accept_3_3 32 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  88 277 (Polychromatic418967fa.accept_13_5_10_4_1_1564 31 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 88 277 (Polychromatic418967fa.accept_20_10_8_17_1_12900 30 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 88 277 (accept_3_3 29 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 88 277 (Polychromatic418967fa.accept_16_12_8_5_1_3316 28 88
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 88 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 88 277 (accept_3_3 26 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  88 277 (Polychromatic418967fa.accept_10_5_8_7_1_2174 25 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 88 277 (Polychromatic418967fa.accept_13_11_10_4_1_1565 24 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 88 277 (accept_3_3 23 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 88 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 22 88
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 88 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 88 277 (accept_3_3 20 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  88 277 (Polychromatic418967fa.accept_10_9_8_7_1_714 19 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 88 277 (Polychromatic418967fa.accept_13_5_10_4_1_1564 18 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 88 277 (accept_3_3 17 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 88 277 (Polychromatic418967fa.accept_26_16_10_17_1_16991 16 88
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 88 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 88 277 (accept_3_3 14 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  88 277 (Polychromatic418967fa.accept_16_13_8_5_1_3298 13 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 88 277 (Polychromatic418967fa.accept_16_12_8_5_1_3316 12 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 88 277 (accept_3_3 11 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 88 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 10 88
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 88 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 88 277 (accept_3_3 8 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 88
  277 (Polychromatic418967fa.accept_13_7_10_4_1_919 7 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 88 277 (Polychromatic418967fa.accept_13_6_10_4_1_957 6 88 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 88 277 (accept_3_3 5 88 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 88 277 (Polychromatic418967fa.accept_16_4_8_5_1_3317 4 88 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 88 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 88 277 (accept_3_3 2 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 88
  277 (Polychromatic418967fa.accept_13_1_10_4_1_954 1 88 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 88 277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 87 277 (allA_succ_of_accept 86 87 277 (accept_3_3 86 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 87 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 85 87 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 87 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 84 87 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 87 277 (accept_3_3 83 87 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 87 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 82
  87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 87 277
  (Polychromatic418967fa.accept_12_9_3_1_1_303 81 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 87 277 (accept_3_3 80 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79
  87 277 (Polychromatic418967fa.accept_15_4_12_7_1_3115 79 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 87 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 87 277 (accept_3_3 77 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 87 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 87 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 87 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 75 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 87 277 (accept_3_3 74 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73
  87 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 73 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 87 277 (Polychromatic418967fa.accept_13_7_9_4_1_918 72 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 87 277 (accept_3_3 71 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 87 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 87 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 87 277
  (Polychromatic418967fa.accept_7_6_3_4_1_294 69 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 87 277 (accept_3_3 68 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67
  87 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 67 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 87 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 87 277 (accept_3_3 65 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 87 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 87 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 87 277
  (Polychromatic418967fa.accept_14_7_3_11_1_2199 63 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 87 277 (accept_3_3 62 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  87 277 (Polychromatic418967fa.accept_22_17_21_13_1_9291 61 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 87 277 (Polychromatic418967fa.accept_13_8_9_4_1_1552 60 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 87 277 (accept_3_3 59 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 87 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 87 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 87 277
  (Polychromatic418967fa.accept_7_1_3_4_1_128 57 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 87 277 (accept_3_3 56 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  87 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 55 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 87 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 87 277 (accept_3_3 53 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 87 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 87 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 87 277
  (Polychromatic418967fa.accept_15_6_12_7_1_1360 51 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 87 277 (accept_3_3 50 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  87 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 49 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 87 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 48 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 87 277 (accept_3_3 47 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 87 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 87 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 87 277
  (Polychromatic418967fa.accept_11_1_10_2_1_58 45 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 87 277 (accept_3_3 44 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  87 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 43 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 87 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 87 277 (accept_3_3 41 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 87 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 87 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 87 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 39 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 87 277 (accept_3_3 38 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  87 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 37 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 87 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 36 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 87 277 (accept_3_3 35 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 87 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 87 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 87 277
  (Polychromatic418967fa.accept_12_9_3_1_1_303 33 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 87 277 (accept_3_3 32 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  87 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 31 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 87 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 87 277 (accept_3_3 29 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 87 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 87 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 87 277
  (Polychromatic418967fa.accept_7_6_3_4_1_294 27 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 87 277 (accept_3_3 26 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  87 277 (Polychromatic418967fa.accept_15_10_12_7_1_1358 25 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 87 277 (Polychromatic418967fa.accept_20_4_7_17_1_5500 24 87 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 87 277 (accept_3_3 23 87 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 87 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 87 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 87 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 21 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 87 277 (accept_3_3 20 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  87 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 19 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 87 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 87 277 (accept_3_3 17 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 87 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 87 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 87 277
  (Polychromatic418967fa.accept_7_1_3_4_1_128 15 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 87 277 (accept_3_3 14 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  87 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 13 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 87 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 12 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 87 277 (accept_3_3 11 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 87 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 87 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 87 277
  (Polychromatic418967fa.accept_12_9_3_1_1_303 9 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 87 277 (accept_3_3 8 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 87
  277 (Polychromatic418967fa.accept_13_7_9_4_1_918 7 87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 87 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 87 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 87 277 (accept_3_3 5 87 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 87 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 87 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 87 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 3
  87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 87 277 (accept_3_3 2 87 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 87 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 1
  87 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 87
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 86 277
  (allA_of_3_1 86 86 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 85 277 (allA_succ_of_accept 84 85 277
  (Polychromatic418967fa.accept_9_3_4_7_1_89 84 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 85 277 (accept_3_3 83 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82
  85 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 82 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 85 277 (Polychromatic418967fa.accept_13_3_7_4_1_435 81 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 85 277 (accept_3_3 80 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 85 277 (Polychromatic418967fa.accept_15_4_10_7_1_1356 79 85 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 85 277
  (Polychromatic418967fa.accept_9_6_4_7_1_300 78 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 85 277 (accept_3_3 77 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76
  85 277 (Polychromatic418967fa.accept_13_11_7_4_1_1561 76 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 85 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 75 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 85 277 (accept_3_3 74 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 85 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 73 85 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 85 277
  (Polychromatic418967fa.accept_10_2_5_7_1_1124 72 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 85 277 (accept_3_3 71 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  85 277 (Polychromatic418967fa.accept_20_10_5_17_1_8556 70 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 85 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 69 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 85 277 (accept_3_3 68 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 85 277 (Polychromatic418967fa.accept_25_17_10_2_1_16990 67 85 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 85 277
  (Polychromatic418967fa.accept_7_3_1_4_1_121 66 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 85 277 (accept_3_3 65 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  85 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 64 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 85 277 (Polychromatic418967fa.accept_10_3_5_7_1_330 63 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 85 277 (accept_3_3 62 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 85 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 61 85 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 85 277
  (Polychromatic418967fa.accept_9_6_4_7_1_300 60 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 85 277 (accept_3_3 59 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  85 277 (Polychromatic418967fa.accept_10_8_5_7_1_358 58 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 85 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 57 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 85 277 (accept_3_3 56 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 85 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 55 85 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 85 277
  (Polychromatic418967fa.accept_7_5_1_4_1_122 54 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 85 277 (accept_3_3 53 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  85 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 52 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 85 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 51 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 85 277 (accept_3_3 50 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 85 277 (Polychromatic418967fa.accept_11_5_8_2_1_588 49 85 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 85 277
  (Polychromatic418967fa.accept_9_3_4_7_1_89 48 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 85 277 (accept_3_3 47 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  85 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 46 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 85 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 45 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 85 277 (accept_3_3 44 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 85 277 (Polychromatic418967fa.accept_10_3_5_7_1_330 43 85 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 85 277
  (Polychromatic418967fa.accept_9_6_4_7_1_300 42 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 85 277 (accept_3_3 41 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  85 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 40 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 85 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 39 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 85 277 (accept_3_3 38 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 85 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 37 85 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 85 277
  (Polychromatic418967fa.accept_13_10_7_4_1_2262 36 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 85 277 (accept_3_3 35 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  85 277 (Polychromatic418967fa.accept_15_4_10_7_1_1356 34 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 85 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 33 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 85 277 (accept_3_3 32 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 85 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 31 85 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 85 277
  (Polychromatic418967fa.accept_9_3_4_7_1_89 30 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 85 277 (accept_3_3 29 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  85 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 28 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 85 277 (Polychromatic418967fa.accept_11_5_8_2_1_588 27 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 85 277 (accept_3_3 26 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 85 277 (Polychromatic418967fa.accept_13_12_7_4_1_3124 25 85 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 85 277
  (Polychromatic418967fa.accept_7_3_1_4_1_121 24 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 85 277 (accept_3_3 23 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  85 277 (Polychromatic418967fa.accept_10_2_5_7_1_1124 22 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 85 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 21 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 85 277 (accept_3_3 20 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 85 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 19 85 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 85 277
  (Polychromatic418967fa.accept_10_8_5_7_1_358 18 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 85 277 (accept_3_3 17 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  85 277 (Polychromatic418967fa.accept_11_5_8_2_1_588 16 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 85 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 15 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 85 277 (accept_3_3 14 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 85 277 (Polychromatic418967fa.accept_10_3_5_7_1_330 13 85 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 85 277
  (Polychromatic418967fa.accept_7_5_1_4_1_122 12 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 85 277 (accept_3_3 11 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  85 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 10 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 85 277 (Polychromatic418967fa.accept_13_9_7_4_1_953 9 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 85 277 (accept_3_3 8 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 85 277 (Polychromatic418967fa.accept_19_7_9_11_1_7493 7 85 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 85 277
  (Polychromatic418967fa.accept_9_6_4_7_1_300 6 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 85 277 (accept_3_3 5 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 85
  277 (Polychromatic418967fa.accept_14_4_1_11_1_5026 4 85 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 85 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 3 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 85 277 (accept_3_3 2 85 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 85 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 1 85 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 85
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 84 277
  (allA_succ_of_accept 83 84 277 (accept_3_3 83 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82
  84 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 82 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 84 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 81 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 84 277 (accept_3_3 80 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 84 277 (Polychromatic418967fa.accept_16_15_4_5_1_1411 79 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 84 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 78 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 84 277 (accept_3_3 77 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76
  84 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 76 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 84 277 (Polychromatic418967fa.accept_11_9_7_2_1_1068 75 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 84 277 (accept_3_3 74 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 84 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 73 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 84 277
  (Polychromatic418967fa.accept_10_2_4_7_1_352 72 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 84 277 (accept_3_3 71 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  84 277 (Polychromatic418967fa.accept_13_5_6_4_1_1582 70 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 84 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 69 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 84 277 (accept_3_3 68 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 84 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 67 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 84 277
  (Polychromatic418967fa.accept_19_9_8_11_1_6072 66 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 84 277 (accept_3_3 65 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  84 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 64 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 84 277 (Polychromatic418967fa.accept_10_3_4_7_1_353 63 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 84 277 (accept_3_3 62 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 84 277 (Polychromatic418967fa.accept_10_1_4_7_1_374 61 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 84 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 60 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 84 277 (accept_3_3 59 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  84 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 58 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 84 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 57 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 84 277 (accept_3_3 56 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 84 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 55 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 84 277
  (Polychromatic418967fa.accept_13_2_6_4_1_1593 54 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 84 277 (accept_3_3 53 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  84 277 (Polychromatic418967fa.accept_10_2_4_7_1_352 52 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 84 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 51 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 84 277 (accept_3_3 50 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 84 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 49 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 84 277
  (Polychromatic418967fa.accept_13_9_6_4_1_2243 48 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 84 277 (accept_3_3 47 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  84 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 46 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 84 277 (Polychromatic418967fa.accept_17_11_16_5_1_3612 45 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 84 277 (accept_3_3 44 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 84 277 (Polychromatic418967fa.accept_10_3_4_7_1_353 43 84 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 84 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 42 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 84 277 (accept_3_3 41 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  84 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 40 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 84 277 (Polychromatic418967fa.accept_18_3_12_7_1_6728 39 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 84 277 (accept_3_3 38 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 84 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 37 84 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 84 277
  (Polychromatic418967fa.accept_13_10_6_4_1_1583 36 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 84 277 (accept_3_3 35 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  84 277 (Polychromatic418967fa.accept_31_3_22_29_1_16989 34 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 84 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 33 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 84 277 (accept_3_3 32 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 84 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 31 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 84 277
  (Polychromatic418967fa.accept_24_6_12_13_1_8587 30 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 84 277 (accept_3_3 29 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  84 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 28 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 84 277 (Polychromatic418967fa.accept_20_7_4_17_1_4132 27 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 84 277 (accept_3_3 26 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 84 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 25 84 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 84 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 24 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 84 277 (accept_3_3 23 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  84 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 22 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 84 277 (Polychromatic418967fa.accept_10_1_4_7_1_374 21 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 84 277 (accept_3_3 20 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 84 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 19 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 84 277
  (Polychromatic418967fa.accept_13_5_6_4_1_1582 18 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 84 277 (accept_3_3 17 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  84 277 (Polychromatic418967fa.accept_15_1_9_7_1_3130 16 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 84 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 15 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 84 277 (accept_3_3 14 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 84 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 13 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 84 277
  (Polychromatic418967fa.accept_10_2_4_7_1_352 12 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 84 277 (accept_3_3 11 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  84 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 10 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 84 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 9 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 84 277 (accept_3_3 8 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 84 277 (Polychromatic418967fa.accept_13_7_6_4_1_933 7 84 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 84 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 6 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 84 277 (accept_3_3 5 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 84
  277 (Polychromatic418967fa.accept_9_4_3_7_1_296 4 84 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 84 277 (Polychromatic418967fa.accept_10_3_4_7_1_353 3 84 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 84 277 (accept_3_3 2 84 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 84 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 1 84 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 84
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 83 277 (allA_of_3_1
  83 83 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 82 277 (allA_succ_of_accept 81 82 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 81 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 82 277 (accept_3_3 80 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79
  82 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 82 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 78 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 82 277 (accept_3_3 77 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 82 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 76 82 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 82 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 75 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 82 277 (accept_3_3 74 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73
  82 277 (Polychromatic418967fa.accept_19_16_6_11_1_6052 73 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 82 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 72 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 82 277 (accept_3_3 71 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 82 277 (Polychromatic418967fa.accept_17_2_14_5_1_2575 70 82 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 82 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 69 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 82 277 (accept_3_3 68 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67
  82 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 82 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 66 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 82 277 (accept_3_3 65 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 82 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 64 82 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 82 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 82 277 (accept_3_3 62 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  82 277 (Polychromatic418967fa.accept_16_13_2_5_1_3336 61 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 82 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 60 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 82 277 (accept_3_3 59 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 82 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 58 82 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 82 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 82 277 (accept_3_3 56 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  82 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 82 277 (Polychromatic418967fa.accept_10_4_2_7_1_373 54 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 82 277 (accept_3_3 53 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 82 277 (Polychromatic418967fa.accept_11_8_5_2_1_1629 52 82 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 82 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 82 277 (accept_3_3 50 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  82 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 49 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 82 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 48 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 82 277 (accept_3_3 47 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 82 277 (Polychromatic418967fa.accept_22_2_16_13_1_10861 46 82 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 82 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 82 277 (accept_3_3 44 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  82 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 82 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 42 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 82 277 (accept_3_3 41 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 82 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 40 82 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 82 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 82 277 (accept_3_3 38 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  82 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 37 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 82 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 36 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 82 277 (accept_3_3 35 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 82 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 34 82 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 82 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 82 277 (accept_3_3 32 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  82 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 82 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 30 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 82 277 (accept_3_3 29 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 82 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 28 82 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 82 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 82 277 (accept_3_3 26 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  82 277 (Polychromatic418967fa.accept_10_5_2_7_1_345 25 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 82 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 24 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 82 277 (accept_3_3 23 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 82 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 22 82 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 82 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 82 277 (accept_3_3 20 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  82 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 82 277 (Polychromatic418967fa.accept_19_18_6_11_1_7696 18 82 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 82 277 (accept_3_3 17 82 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 82 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 16 82 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 82 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 82 277 (accept_3_3 14 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  82 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 13 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 82 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 12 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 82 277 (accept_3_3 11 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 82 277 (Polychromatic418967fa.accept_17_10_14_5_1_11167 10 82 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 82 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 82 277 (accept_3_3 8 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 82
  277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 82 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 6 82 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 82 277 (accept_3_3 5 82 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 82 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 4 82 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 82 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 82
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 82 277 (accept_3_3 2 82 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 82 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 1
  82 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 82
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 81 277
  (allA_succ_of_accept 80 81 277 (accept_3_3 80 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79
  81 277 (Polychromatic418967fa.accept_13_1_3_4_1_925 79 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 81 277 (Polychromatic418967fa.accept_17_10_13_5_1_3513 78 81 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 81 277 (accept_3_3 77 81 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 81 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 81 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 81 277
  (Polychromatic418967fa.accept_11_9_4_2_1_600 75 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 81 277 (accept_3_3 74 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73
  81 277 (Polychromatic418967fa.accept_15_13_6_7_1_1369 73 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 81 277 (Polychromatic418967fa.accept_11_6_4_2_1_599 72 81 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 81 277 (accept_3_3 71 81 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 81 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 70 81 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 81 277
  (Polychromatic418967fa.accept_19_12_5_11_1_16988 69 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 81 277 (accept_3_3 68 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 81 277 (Polychromatic418967fa.accept_19_10_5_11_1_7597 67 81 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 81 277 (Polychromatic418967fa.accept_10_6_1_7_1_342 66 81 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 81 277 (accept_3_3 65 81 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 81 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 64
  81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 81 277
  (Polychromatic418967fa.accept_12_3_9_1_1_290 63 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 81 277 (accept_3_3 62 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  81 277 (Polychromatic418967fa.accept_11_6_4_2_1_599 61 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 81 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 60 81 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 81 277 (accept_3_3 59 81 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 81 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 81 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 81 277
  (Polychromatic418967fa.accept_15_12_6_7_1_1353 57 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 81 277 (accept_3_3 56 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  81 277 (Polychromatic418967fa.accept_19_17_5_11_1_7509 55 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 81 277 (Polychromatic418967fa.accept_10_4_1_7_1_371 54 81 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 81 277 (accept_3_3 53 81 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 81 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 81 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 81 277
  (Polychromatic418967fa.accept_12_3_9_1_1_290 51 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 81 277 (accept_3_3 50 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  81 277 (Polychromatic418967fa.accept_17_15_13_5_1_9877 49 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 81 277 (Polychromatic418967fa.accept_19_10_5_11_1_7597 48 81 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 81 277 (accept_3_3 47 81 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 81 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 81 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 81 277
  (Polychromatic418967fa.accept_16_13_1_5_1_5469 45 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 81 277 (accept_3_3 44 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  81 277 (Polychromatic418967fa.accept_15_13_6_7_1_1369 43 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 81 277 (Polychromatic418967fa.accept_11_9_4_2_1_600 42 81 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 81 277 (accept_3_3 41 81 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 81 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 81 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 81 277
  (Polychromatic418967fa.accept_11_6_4_2_1_599 39 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 81 277 (accept_3_3 38 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  81 277 (Polychromatic418967fa.accept_25_12_6_2_1_16987 37 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 81 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 36 81 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 81 277 (accept_3_3 35 81 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 81 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 81 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 81 277
  (Polychromatic418967fa.accept_13_7_3_4_1_459 33 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 81 277 (accept_3_3 32 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  81 277 (Polychromatic418967fa.accept_11_9_4_2_1_600 31 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 81 277 (Polychromatic418967fa.accept_20_10_1_17_1_8614 30 81 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 81 277 (accept_3_3 29 81 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 81 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 81 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 81 277
  (Polychromatic418967fa.accept_12_3_9_1_1_290 27 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 81 277 (accept_3_3 26 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  81 277 (Polychromatic418967fa.accept_13_12_3_4_1_928 25 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 81 277 (Polychromatic418967fa.accept_10_4_1_7_1_371 24 81 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 81 277 (accept_3_3 23 81 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 81 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 81 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 81 277
  (Polychromatic418967fa.accept_18_3_9_7_1_1839 21 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 81 277 (accept_3_3 20 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  81 277 (Polychromatic418967fa.accept_21_19_18_4_1_4977 19 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 81 277 (Polychromatic418967fa.accept_20_18_1_17_1_4085 18 81 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 81 277 (accept_3_3 17 81 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 81 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 81 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 81 277
  (Polychromatic418967fa.accept_12_3_9_1_1_290 15 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 81 277 (accept_3_3 14 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  81 277 (Polychromatic418967fa.accept_15_13_6_7_1_1369 13 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 81 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 12 81 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 81 277 (accept_3_3 11 81 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 81 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 81 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 81 277
  (Polychromatic418967fa.accept_11_9_4_2_1_600 9 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 81 277 (accept_3_3 8 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 81
  277 (Polychromatic418967fa.accept_13_7_3_4_1_459 7 81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 81 277 (Polychromatic418967fa.accept_10_6_1_7_1_342 6 81 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 81 277 (accept_3_3 5 81 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 81 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 81 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 81 277 (Polychromatic418967fa.accept_12_3_9_1_1_290 3
  81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 81 277 (accept_3_3 2 81 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 81 277 (Polychromatic418967fa.accept_13_1_3_4_1_925 1
  81 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 81
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 80 277 (allA_of_3_1 80
  80 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 79 277 (allA_succ_of_accept 78 79 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 78 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 79 277 (accept_3_3 77 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76
  79 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 76 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 79 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 75 79 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 79 277 (accept_3_3 74 79 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 79 277 (Polychromatic418967fa.accept_21_10_16_4_1_4973 73 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 79 277
  (Polychromatic418967fa.accept_10_2_9_7_1_720 72 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 79 277 (accept_3_3 71 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  79 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 79 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 69 79 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 79 277 (accept_3_3 68 79 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 79 277 (Polychromatic418967fa.accept_17_16_11_5_1_9843 67 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 79 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 66 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 79 277 (accept_3_3 65 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  79 277 (Polychromatic418967fa.accept_24_16_7_13_1_13663 64 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 79 277 (Polychromatic418967fa.accept_15_3_4_7_1_1352 63 79 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 79 277 (accept_3_3 62 79 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 79 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 61 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 79 277
  (Polychromatic418967fa.accept_23_14_10_1_1_16986 60 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 79 277 (accept_3_3 59 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 79 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 79 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 79 277 (Polychromatic418967fa.accept_13_5_1_4_1_3966 57 79 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 79 277 (accept_3_3 56 79 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 79 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 55
  79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 79 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 54 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 79 277 (accept_3_3 53 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  79 277 (Polychromatic418967fa.accept_10_2_9_7_1_720 52 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 79 277 (Polychromatic418967fa.accept_19_13_3_11_1_4706 51 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 79 277 (accept_3_3 50 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 79 277 (Polychromatic418967fa.accept_13_10_1_4_1_3103 49 79
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 79 277
  (Polychromatic418967fa.accept_7_6_2_4_1_291 48 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 79 277 (accept_3_3 47 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  79 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 79 277 (Polychromatic418967fa.accept_24_21_7_13_1_16985 45 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 79 277 (accept_3_3 44 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 79 277 (Polychromatic418967fa.accept_23_20_10_1_1_16984 43 79
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 79 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 42 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 79 277 (accept_3_3 41 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  79 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 40 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 79 277 (Polychromatic418967fa.accept_19_1_3_11_1_7545 39 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 79 277 (accept_3_3 38 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 79 277 (Polychromatic418967fa.accept_19_18_3_11_1_6066 37 79
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 79 277
  (Polychromatic418967fa.accept_13_10_1_4_1_3103 36 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 79 277 (accept_3_3 35 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  79 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 79 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 33 79 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 79 277 (accept_3_3 32 79 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 79 277 (Polychromatic418967fa.accept_13_5_1_4_1_3966 31 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 79 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 30 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 79 277 (accept_3_3 29 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  79 277 (Polychromatic418967fa.accept_10_8_9_7_1_1118 28 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 79 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 27 79 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 79 277 (accept_3_3 26 79 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 79 277 (Polychromatic418967fa.accept_15_10_4_7_1_3127 25 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 79 277
  (Polychromatic418967fa.accept_17_7_11_5_1_3539 24 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 79 277 (accept_3_3 23 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  79 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 79 277 (Polychromatic418967fa.accept_19_2_3_11_1_10505 21 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 79 277 (accept_3_3 20 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 79 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 19 79 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 79 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 79 277 (accept_3_3 17 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  79 277 (Polychromatic418967fa.accept_13_3_1_4_1_945 16 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 79 277 (Polychromatic418967fa.accept_17_15_11_5_1_9866 15 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 79 277 (accept_3_3 14 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 79 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 13 79 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 79 277
  (Polychromatic418967fa.accept_7_5_2_4_1_126 12 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 79 277 (accept_3_3 11 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  79 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 79 277 (Polychromatic418967fa.accept_19_9_3_11_1_7505 9 79 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 79 277 (accept_3_3 8 79 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 79 277 (Polychromatic418967fa.accept_17_7_11_5_1_3539 7 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 79 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 79 277 (accept_3_3 5 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 79
  277 (Polychromatic418967fa.accept_16_4_15_5_1_5537 4 79 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 79 277 (Polychromatic418967fa.accept_13_3_1_4_1_945 3 79 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 79 277 (accept_3_3 2 79 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 79 277 (Polychromatic418967fa.accept_16_1_15_5_1_708 1 79 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 79
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 78 277
  (allA_succ_of_accept 77 78 277 (accept_3_3 77 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76
  78 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 76 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 78 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 78 277 (accept_3_3 74 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 78 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 73 78 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 78 277
  (Polychromatic418967fa.accept_15_12_3_7_1_4123 72 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 78 277 (accept_3_3 71 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70
  78 277 (Polychromatic418967fa.accept_15_10_3_7_1_715 70 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 78 277 (Polychromatic418967fa.accept_10_9_8_7_1_714 69 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 78 277 (accept_3_3 68 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 78 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 78 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 78 277
  (Polychromatic418967fa.accept_7_3_1_4_1_121 66 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 78 277 (accept_3_3 65 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  78 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 64 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 78 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 78 277 (accept_3_3 62 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 78 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 61 78 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 78 277
  (Polychromatic418967fa.accept_14_4_8_11_1_794 60 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 78 277 (accept_3_3 59 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  78 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 58 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 78 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 57 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 78 277 (accept_3_3 56 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 78 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 78 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 78 277
  (Polychromatic418967fa.accept_7_5_1_4_1_122 54 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 78 277 (accept_3_3 53 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  78 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 52 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 78 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 78 277 (accept_3_3 50 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 78 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 49 78 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 78 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 48 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 78 277 (accept_3_3 47 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  78 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 46 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 78 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 45 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 78 277 (accept_3_3 44 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 78 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 78 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 78 277
  (Polychromatic418967fa.accept_15_12_3_7_1_4123 42 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 78 277 (accept_3_3 41 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  78 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 40 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 78 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 78 277 (accept_3_3 38 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 78 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 37 78 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 78 277
  (Polychromatic418967fa.accept_11_3_1_2_1_1063 36 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 78 277 (accept_3_3 35 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  78 277 (Polychromatic418967fa.accept_15_4_3_7_1_713 34 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 78 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 33 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 78 277 (accept_3_3 32 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 78 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 78 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 78 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 30 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 78 277 (accept_3_3 29 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  78 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 28 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 78 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 78 277 (accept_3_3 26 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 78 277 (Polychromatic418967fa.accept_10_5_8_7_1_2174 25 78 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 78 277
  (Polychromatic418967fa.accept_7_3_1_4_1_121 24 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 78 277 (accept_3_3 23 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  78 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 22 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 78 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 21 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 78 277 (accept_3_3 20 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 78 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 78 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 78 277
  (Polychromatic418967fa.accept_14_4_8_11_1_794 18 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 78 277 (accept_3_3 17 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  78 277 (Polychromatic418967fa.accept_19_16_2_11_1_4705 16 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 78 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 78 277 (accept_3_3 14 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 78 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 13 78 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 78 277
  (Polychromatic418967fa.accept_7_5_1_4_1_122 12 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 78 277 (accept_3_3 11 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  78 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 10 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 78 277 (Polychromatic418967fa.accept_10_9_8_7_1_714 9 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 78 277 (accept_3_3 8 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 78 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 78 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 78 277
  (Polychromatic418967fa.accept_21_6_15_4_1_5021 6 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 78 277 (accept_3_3 5 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 78
  277 (Polychromatic418967fa.accept_9_4_6_7_1_286 4 78 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 78 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 78 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 78 277 (accept_3_3 2 78 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 78 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 1 78 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 78
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 77 277 (allA_of_3_1 77 77
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 76 277 (allA_succ_of_accept 75 76 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 75 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 76 277 (accept_3_3 74 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73
  76 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 73 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 76 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 72 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 76 277 (accept_3_3 71 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 76 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 70 76 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 76 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 69 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 76 277 (accept_3_3 68 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67
  76 277 (Polychromatic418967fa.accept_11_1_10_2_1_58 67 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 76 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 66 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 76 277 (accept_3_3 65 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 76 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 64 76 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 76 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 63 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 76 277 (accept_3_3 62 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  76 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 61 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 76 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 60 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 76 277 (accept_3_3 59 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 76 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 58 76 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 76 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 76 277 (accept_3_3 56 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  76 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 55 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 76 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 54 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 76 277 (accept_3_3 53 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 76 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 52 76 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 76 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 51 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 76 277 (accept_3_3 50 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  76 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 49 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 76 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 48 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 76 277 (accept_3_3 47 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 76 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 46 76 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 76 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 76 277 (accept_3_3 44 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  76 277 (Polychromatic418967fa.accept_10_3_6_7_1_2188 43 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 76 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 42 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 76 277 (accept_3_3 41 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 76 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 40 76 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 76 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 76 277 (accept_3_3 38 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  76 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 37 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 76 277 (Polychromatic418967fa.accept_13_10_11_4_1_2248 36 76 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 76 277 (accept_3_3 35 76 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 76 277 (Polychromatic418967fa.accept_11_1_10_2_1_58 34 76 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 76 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 76 277 (accept_3_3 32 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  76 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 31 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 76 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 30 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 76 277 (accept_3_3 29 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 76 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 28 76 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 76 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 76 277 (accept_3_3 26 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  76 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 25 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 76 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 24 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 76 277 (accept_3_3 23 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 76 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 22 76 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 76 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 76 277 (accept_3_3 20 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  76 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 19 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 76 277 (Polychromatic418967fa.accept_21_18_13_4_1_14089 18 76 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 76 277 (accept_3_3 17 76 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 76 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 16 76 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 76 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 76 277 (accept_3_3 14 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  76 277 (Polychromatic418967fa.accept_10_3_6_7_1_2188 13 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 76 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 12 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 76 277 (accept_3_3 11 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 76 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 10 76 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 76 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 76 277 (accept_3_3 8 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 76
  277 (Polychromatic418967fa.accept_13_7_11_4_1_2247 7 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 76 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 6 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 76 277 (accept_3_3 5 76 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 76 277 (Polychromatic418967fa.accept_16_4_12_5_1_2287 4 76 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 76 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 76 277 (accept_3_3 2 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 76
  277 (Polychromatic418967fa.accept_8_1_4_5_1_48 1 76 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 76 277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 75 277
  (allA_succ_of_accept 74 75 277 (accept_3_3 74 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73
  75 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 73 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 75 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 72 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 75 277 (accept_3_3 71 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 75 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 75 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 75 277
  (Polychromatic418967fa.accept_7_6_5_4_1_297 69 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 75 277 (accept_3_3 68 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67
  75 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 67 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 75 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 75 277 (accept_3_3 65 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 75 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 75 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 75 277
  (Polychromatic418967fa.accept_10_3_5_7_1_330 63 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 75 277 (accept_3_3 62 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  75 277 (Polychromatic418967fa.accept_19_4_18_11_1_7528 61 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 75 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 60 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 75 277 (accept_3_3 59 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 75 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 75 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 75 277
  (Polychromatic418967fa.accept_7_1_5_4_1_134 57 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 75 277 (accept_3_3 56 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  75 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 55 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 75 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 75 277 (accept_3_3 53 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 75 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 75 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 75 277
  (Polychromatic418967fa.accept_7_2_5_4_1_115 51 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 75 277 (accept_3_3 50 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  75 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 49 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 75 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 48 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 75 277 (accept_3_3 47 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 75 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 75 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 75 277
  (Polychromatic418967fa.accept_12_9_3_1_1_303 45 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 75 277 (accept_3_3 44 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  75 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 43 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 75 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 75 277 (accept_3_3 41 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 75 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 75 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 75 277
  (Polychromatic418967fa.accept_16_7_11_5_1_4402 39 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 75 277 (accept_3_3 38 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  75 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 37 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 75 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 36 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 75 277 (accept_3_3 35 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 75 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 75 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 75 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 33 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 75 277 (accept_3_3 32 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  75 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 31 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 75 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 75 277 (accept_3_3 29 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 75 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 75 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 75 277
  (Polychromatic418967fa.accept_7_6_5_4_1_297 27 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 75 277 (accept_3_3 26 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  75 277 (Polychromatic418967fa.accept_16_9_11_5_1_2279 25 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 75 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 24 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 75 277 (accept_3_3 23 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 75 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 75 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 75 277
  (Polychromatic418967fa.accept_12_9_3_1_1_303 21 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 75 277 (accept_3_3 20 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  75 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 19 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 75 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 75 277 (accept_3_3 17 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 75 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 75 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 75 277
  (Polychromatic418967fa.accept_7_1_5_4_1_134 15 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 75 277 (accept_3_3 14 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  75 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 13 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 75 277 (Polychromatic418967fa.accept_10_2_5_7_1_1124 12 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 75 277 (accept_3_3 11 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 75 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 75 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 75 277
  (Polychromatic418967fa.accept_7_2_5_4_1_115 9 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 75 277 (accept_3_3 8 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 75
  277 (Polychromatic418967fa.accept_11_7_9_2_1_260 7 75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 75 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 75 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 75 277 (accept_3_3 5 75 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 75 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 75 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 75 277 (Polychromatic418967fa.accept_10_3_5_7_1_330 3
  75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 75 277 (accept_3_3 2 75 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 75 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 1
  75 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 75
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 74 277 (allA_of_3_1 74 74
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 73 277 (allA_succ_of_accept 72 73 277
  (Polychromatic418967fa.accept_19_15_16_11_1_7689 72 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 73 277 (accept_3_3 71 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 73 277 (Polychromatic418967fa.accept_18_16_1_7_1_4083 70 73 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 73 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 69 73 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 73 277 (accept_3_3 68 73 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 73 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 67
  73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 73 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 66 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 73 277 (accept_3_3 65 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  73 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 64 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 73 277 (Polychromatic418967fa.accept_13_11_8_4_1_3950 63 73 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 73 277 (accept_3_3 62 73 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 73 277 (Polychromatic418967fa.accept_13_9_8_4_1_937 61 73 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 73 277
  (Polychromatic418967fa.accept_8_4_1_5_1_186 60 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 73 277 (accept_3_3 59 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  73 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 58 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 73 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 57 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 73 277 (accept_3_3 56 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 73 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 55 73 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 73 277
  (Polychromatic418967fa.accept_10_4_3_7_1_1110 54 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 73 277 (accept_3_3 53 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  73 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 52 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 73 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 51 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 73 277 (accept_3_3 50 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 73 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 49 73 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 73 277
  (Polychromatic418967fa.accept_7_6_3_4_1_294 48 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 73 277 (accept_3_3 47 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  73 277 (Polychromatic418967fa.accept_10_6_3_7_1_2197 46 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 73 277 (Polychromatic418967fa.accept_10_5_3_7_1_1108 45 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 73 277 (accept_3_3 44 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 73 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 43 73 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 73 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 42 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 73 277 (accept_3_3 41 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  73 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 40 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 73 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 39 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 73 277 (accept_3_3 38 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 73 277 (Polychromatic418967fa.accept_13_11_8_4_1_3950 37 73 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 73 277
  (Polychromatic418967fa.accept_7_1_3_4_1_128 36 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 73 277 (accept_3_3 35 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  73 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 34 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 73 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 33 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 73 277 (accept_3_3 32 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 73 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 31 73 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 73 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 30 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 73 277 (accept_3_3 29 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  73 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 28 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 73 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 27 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 73 277 (accept_3_3 26 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 73 277 (Polychromatic418967fa.accept_10_5_3_7_1_1108 25 73 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 73 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 24 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 73 277 (accept_3_3 23 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  73 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 22 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 73 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 21 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 73 277 (accept_3_3 20 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 73 277 (Polychromatic418967fa.accept_21_19_10_4_1_14102 19 73 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 73 277
  (Polychromatic418967fa.accept_22_18_7_13_1_10819 18 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 73 277 (accept_3_3 17 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 73 277 (Polychromatic418967fa.accept_10_6_3_7_1_2197 16 73 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 73 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 15 73 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 73 277 (accept_3_3 14 73 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 73 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 13
  73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 73 277
  (Polychromatic418967fa.accept_8_4_1_5_1_186 12 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 73 277 (accept_3_3 11 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  73 277 (Polychromatic418967fa.accept_13_10_8_4_1_3098 10 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 73 277 (Polychromatic418967fa.accept_11_9_7_2_1_1068 9 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 73 277 (accept_3_3 8 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 73 277 (Polychromatic418967fa.accept_14_7_3_11_1_2199 7 73 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 73 277
  (Polychromatic418967fa.accept_7_6_3_4_1_294 6 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 73 277 (accept_3_3 5 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 73
  277 (Polychromatic418967fa.accept_8_4_1_5_1_186 4 73 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 73 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 3 73 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 73 277 (accept_3_3 2 73 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 73 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 1 73 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 73
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 72 277 (allA_succ_of_accept 71
  72 277 (accept_3_3 71 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 72 277
  (Polychromatic418967fa.accept_11_4_6_2_1_51 70 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 69 72 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 69 72 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 72 277 (accept_3_3 68 72 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 72 277 (Polychromatic418967fa.accept_16_3_8_5_1_6790 67 72 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 72 277 (Polychromatic418967fa.accept_15_6_12_7_1_1360
  66 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 72 277 (accept_3_3 65
  72 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 72 277
  (Polychromatic418967fa.accept_10_4_2_7_1_373 64 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 72 277 (Polychromatic418967fa.accept_13_11_7_4_1_1561 63 72 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 72 277 (accept_3_3 62 72 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 72 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 61 72 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 72 277 (Polychromatic418967fa.accept_16_12_8_5_1_3316
  60 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 72 277 (accept_3_3 59
  72 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 72 277
  (Polychromatic418967fa.accept_13_6_7_4_1_2264 58 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 72 277 (Polychromatic418967fa.accept_17_6_4_5_1_3625 57 72 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 72 277 (accept_3_3 56 72 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 72 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 55 72 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 72 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 54
  72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 72 277 (accept_3_3 53 72
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 72 277
  (Polychromatic418967fa.accept_16_4_8_5_1_3317 52 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 72 277 (Polychromatic418967fa.accept_13_12_7_4_1_3124 51 72 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 72 277 (accept_3_3 50 72 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 72 277 (Polychromatic418967fa.accept_10_9_2_7_1_1096 49 72 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 72 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 48
  72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 72 277 (accept_3_3 47 72
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 72 277
  (Polychromatic418967fa.accept_20_6_12_17_1_8581 46 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 72 277 (Polychromatic418967fa.accept_10_5_2_7_1_345 45 72 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 72 277 (accept_3_3 44 72 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 72 277 (Polychromatic418967fa.accept_16_11_8_5_1_4366 43 72 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 72 277
  (Polychromatic418967fa.accept_13_3_7_4_1_435 42 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 72 277 (accept_3_3 41 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  72 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 40 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 72 277 (Polychromatic418967fa.accept_10_9_2_7_1_1096 39 72 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 72 277 (accept_3_3 38 72 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 72 277 (Polychromatic418967fa.accept_11_4_6_2_1_51 37 72 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 72 277
  (Polychromatic418967fa.accept_13_10_7_4_1_2262 36 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 72 277 (accept_3_3 35 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  72 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 34 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 72 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 33 72 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 72 277 (accept_3_3 32 72 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 72 277 (Polychromatic418967fa.accept_22_9_6_13_1_12496 31 72 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 72 277
  (Polychromatic418967fa.accept_25_5_22_2_1_16983 30 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 72 277 (accept_3_3 29 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  72 277 (Polychromatic418967fa.accept_16_12_8_5_1_3316 28 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 72 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 27 72 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 72 277 (accept_3_3 26 72 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 72 277 (Polychromatic418967fa.accept_10_5_2_7_1_345 25 72 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 72 277
  (Polychromatic418967fa.accept_10_4_2_7_1_373 24 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 72 277 (accept_3_3 23 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  72 277 (Polychromatic418967fa.accept_13_9_7_4_1_953 22 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 72 277 (Polychromatic418967fa.accept_15_6_12_7_1_1360 21 72 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 72 277 (accept_3_3 20 72 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 72 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 19 72 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 72 277
  (Polychromatic418967fa.accept_15_3_12_7_1_1346 18 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 72 277 (accept_3_3 17 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  72 277 (Polychromatic418967fa.accept_13_3_7_4_1_435 16 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 72 277 (Polychromatic418967fa.accept_10_5_2_7_1_345 15 72 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 72 277 (accept_3_3 14 72 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 72 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 13 72 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 72 277
  (Polychromatic418967fa.accept_7_5_2_4_1_126 12 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 72 277 (accept_3_3 11 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  72 277 (Polychromatic418967fa.accept_13_10_7_4_1_2262 10 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 72 277 (Polychromatic418967fa.accept_10_9_2_7_1_1096 9 72 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 72 277 (accept_3_3 8 72 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 72 277 (Polychromatic418967fa.accept_19_7_15_11_1_3420 7 72 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 72 277
  (Polychromatic418967fa.accept_7_6_2_4_1_291 6 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 72 277 (accept_3_3 5 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 72
  277 (Polychromatic418967fa.accept_10_4_2_7_1_373 4 72 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 72 277 (Polychromatic418967fa.accept_13_3_7_4_1_435 3 72 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 72 277 (accept_3_3 2 72 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 72 277 (Polychromatic418967fa.accept_17_1_4_5_1_3501 1 72 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 72
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 71 277 (allA_of_3_1 71 71 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 70 277 (allA_succ_of_accept 69 70 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 69 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 70 277 (accept_3_3 68 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67
  70 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 70 277 (Polychromatic418967fa.accept_13_1_5_4_1_463 66 70 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 70 277 (accept_3_3 65 70 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 70 277 (Polychromatic418967fa.accept_11_9_4_2_1_600 64 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 70 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 70 277 (accept_3_3 62 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  70 277 (Polychromatic418967fa.accept_11_6_4_2_1_599 61 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 70 277 (Polychromatic418967fa.accept_19_3_13_11_1_2220 60 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 70 277 (accept_3_3 59 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 70 277 (Polychromatic418967fa.accept_13_6_5_4_1_3924 58 70 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 70 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 70 277 (accept_3_3 56 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  70 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 70 277 (Polychromatic418967fa.accept_13_2_5_4_1_3926 54 70 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 70 277 (accept_3_3 53 70 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 70 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 52 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 70 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 70 277 (accept_3_3 50 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  70 277 (Polychromatic418967fa.accept_13_10_5_4_1_3107 49 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 70 277 (Polychromatic418967fa.accept_13_9_5_4_1_1591 48 70 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 70 277 (accept_3_3 47 70 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 70 277 (Polychromatic418967fa.accept_15_1_10_7_1_4087 46 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 70 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 70 277 (accept_3_3 44 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  70 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 70 277 (Polychromatic418967fa.accept_11_9_4_2_1_600 42 70 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 70 277 (accept_3_3 41 70 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 70 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 40 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 70 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 70 277 (accept_3_3 38 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  70 277 (Polychromatic418967fa.accept_17_3_2_5_1_2556 37 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 70 277 (Polychromatic418967fa.accept_13_10_5_4_1_3107 36 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 70 277 (accept_3_3 35 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 70 277 (Polychromatic418967fa.accept_15_4_10_7_1_1356 34 70
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 70 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 70 277 (accept_3_3 32 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  70 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 70 277 (Polychromatic418967fa.accept_24_6_22_13_1_8579 30 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 70 277 (accept_3_3 29 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 70 277 (Polychromatic418967fa.accept_11_6_4_2_1_599 28 70 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 70 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 70 277 (accept_3_3 26 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  70 277 (Polychromatic418967fa.accept_13_12_5_4_1_3133 25 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 70 277 (Polychromatic418967fa.accept_19_5_13_11_1_6089 24 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 70 277 (accept_3_3 23 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 70 277 (Polychromatic418967fa.accept_13_9_5_4_1_1591 22 70 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 70 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 70 277 (accept_3_3 20 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  70 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 70 277 (Polychromatic418967fa.accept_15_3_10_7_1_2196 18 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 70 277 (accept_3_3 17 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 70 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 16 70 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 70 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 70 277 (accept_3_3 14 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  70 277 (Polychromatic418967fa.accept_20_13_10_17_1_5510 13 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 70 277 (Polychromatic418967fa.accept_13_12_5_4_1_3133 12 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 70 277 (accept_3_3 11 70 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 70 277 (Polychromatic418967fa.accept_13_10_5_4_1_3107 10 70
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 70 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 70 277 (accept_3_3 8 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 70
  277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 70 277 (Polychromatic418967fa.accept_11_6_4_2_1_599 6 70 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 70 277 (accept_3_3 5 70 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 70 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 4 70 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 70 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 70
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 70 277 (accept_3_3 2 70 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 70 277 (Polychromatic418967fa.accept_13_1_5_4_1_463 1
  70 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 70
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 69 277 (allA_succ_of_accept 68 69
  277 (accept_3_3 68 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 69 277
  (Polychromatic418967fa.accept_9_4_6_7_1_286 67 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 69 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 66 69 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 69 277 (accept_3_3 65 69 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 69 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 69 277 (Polychromatic418967fa.accept_12_3_9_1_1_290
  63 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 69 277 (accept_3_3 62
  69 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 69 277
  (Polychromatic418967fa.accept_7_5_6_4_1_117 61 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 69 277 (Polychromatic418967fa.accept_19_3_12_11_1_7619 60 69 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 69 277 (accept_3_3 59 69 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 69 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 69 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 57
  69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 69 277 (accept_3_3 56 69
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 69 277
  (Polychromatic418967fa.accept_9_1_6_7_1_285 55 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 69 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 54 69 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 69 277 (accept_3_3 53 69 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 69 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 69 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 51
  69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 69 277 (accept_3_3 50 69
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 69 277
  (Polychromatic418967fa.accept_9_4_6_7_1_286 49 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 69 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 48 69 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 69 277 (accept_3_3 47 69 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 69 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 69 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 45
  69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 69 277 (accept_3_3 44 69
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 69 277
  (Polychromatic418967fa.accept_15_13_9_7_1_2194 43 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 69 277 (Polychromatic418967fa.accept_10_2_9_7_1_720 42 69 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 69 277 (accept_3_3 41 69 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 69 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 69 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 39
  69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 69 277 (accept_3_3 38 69
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 69 277 (Polychromatic418967fa.accept_7_2_6_4_1_29
  37 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 69 277
  (Polychromatic418967fa.accept_21_15_6_4_1_4990 36 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 69 277 (accept_3_3 35 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  69 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 69 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 33 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 69 277 (accept_3_3 32 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 69 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 31 69 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 69 277
  (Polychromatic418967fa.accept_7_2_6_4_1_29 30 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 69 277 (accept_3_3 29 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  69 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 69 277 (Polychromatic418967fa.accept_12_3_9_1_1_290 27 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 69 277 (accept_3_3 26 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 69 277 (Polychromatic418967fa.accept_24_1_21_13_1_15451 25 69 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 69 277
  (Polychromatic418967fa.accept_7_3_6_4_1_30 24 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 69 277 (accept_3_3 23 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  69 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 69 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 21 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 69 277 (accept_3_3 20 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 69 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 19 69 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 69 277
  (Polychromatic418967fa.accept_10_8_9_7_1_1118 18 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 69 277 (accept_3_3 17 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  69 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 69 277 (Polychromatic418967fa.accept_12_3_9_1_1_290 15 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 69 277 (accept_3_3 14 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 69 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 13 69 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 69 277
  (Polychromatic418967fa.accept_7_5_6_4_1_117 12 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 69 277 (accept_3_3 11 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  69 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 69 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 9 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 69 277 (accept_3_3 8 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 69 277 (Polychromatic418967fa.accept_19_7_12_11_1_7621 7 69 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 69 277
  (Polychromatic418967fa.accept_17_6_1_5_1_3552 6 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 69 277 (accept_3_3 5 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 69
  277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 69 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 69 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 3 69 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 69 277 (accept_3_3 2 69 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 69 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 1 69 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 69
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 68 277 (allA_of_3_1 68 68 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 67 277 (allA_succ_of_accept 66 67 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 66 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 67 277 (accept_3_3 65 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64
  67 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 64 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 67 277 (Polychromatic418967fa.accept_13_11_2_4_1_1590 63 67 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 67 277 (accept_3_3 62 67 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 67 277 (Polychromatic418967fa.accept_25_11_17_2_1_16982 61 67
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 67 277
  (Polychromatic418967fa.accept_9_6_4_7_1_300 60 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 67 277 (accept_3_3 59 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  67 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 67 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 57 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 67 277 (accept_3_3 56 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 67 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 55 67 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 67 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 54 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 67 277 (accept_3_3 53 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  67 277 (Polychromatic418967fa.accept_17_1_16_5_1_3670 52 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 67 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 51 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 67 277 (accept_3_3 50 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 67 277 (Polychromatic418967fa.accept_20_9_7_17_1_1655 49 67 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 67 277
  (Polychromatic418967fa.accept_9_3_4_7_1_89 48 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 67 277 (accept_3_3 47 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  67 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 67 277 (Polychromatic418967fa.accept_13_6_2_4_1_923 45 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 67 277 (accept_3_3 44 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 67 277 (Polychromatic418967fa.accept_11_10_1_2_1_1624 43 67 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 67 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 42 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 67 277 (accept_3_3 41 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  67 277 (Polychromatic418967fa.accept_16_8_3_5_1_5512 40 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 67 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 39 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 67 277 (accept_3_3 38 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 67 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 37 67 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 67 277
  (Polychromatic418967fa.accept_11_3_1_2_1_1063 36 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 67 277 (accept_3_3 35 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  67 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 67 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 33 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 67 277 (accept_3_3 32 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 67 277 (Polychromatic418967fa.accept_13_5_2_4_1_3955 31 67 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 67 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 30 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 67 277 (accept_3_3 29 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  67 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 28 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 67 277 (Polychromatic418967fa.accept_19_8_10_11_1_7614 27 67 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 67 277 (accept_3_3 26 67 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 67 277 (Polychromatic418967fa.accept_11_3_1_2_1_1063 25 67 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 67 277
  (Polychromatic418967fa.accept_9_6_4_7_1_300 24 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 67 277 (accept_3_3 23 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  67 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 67 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 21 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 67 277 (accept_3_3 20 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 67 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 19 67 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 67 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 67 277 (accept_3_3 17 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  67 277 (Polychromatic418967fa.accept_20_16_7_17_1_5459 16 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 67 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 15 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 67 277 (accept_3_3 14 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 67 277 (Polychromatic418967fa.accept_28_13_11_25_1_16981 13 67 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 67 277
  (Polychromatic418967fa.accept_9_3_4_7_1_89 12 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 67 277 (accept_3_3 11 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  67 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 67 277 (Polychromatic418967fa.accept_20_9_7_17_1_1655 9 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 67 277 (accept_3_3 8 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 67 277 (Polychromatic418967fa.accept_24_7_19_13_1_6703 7 67 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 67 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 67 277 (accept_3_3 5 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 67
  277 (Polychromatic418967fa.accept_17_4_16_5_1_8635 4 67 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 67 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 3 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 67 277 (accept_3_3 2 67 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 67 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 1 67 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 67
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 66 277 (allA_succ_of_accept 65 66
  277 (accept_3_3 65 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 66 277
  (Polychromatic418967fa.accept_7_1_3_4_1_128 64 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 66 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 66 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 66 277 (accept_3_3 62 66 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 66 277 (Polychromatic418967fa.accept_10_1_6_7_1_710 61 66 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 66 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 60
  66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 66 277 (accept_3_3 59 66
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 66 277
  (Polychromatic418967fa.accept_9_4_3_7_1_296 58 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 66 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 57 66 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 66 277 (accept_3_3 56 66 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 66 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 66 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 66 277 (Polychromatic418967fa.accept_21_12_3_4_1_4988
  54 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 66 277 (accept_3_3 53
  66 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 66 277
  (Polychromatic418967fa.accept_19_14_9_11_1_7555 52 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 66 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 66 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 66 277 (accept_3_3 50 66 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 66 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 49 66 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 66 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 48
  66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 66 277 (accept_3_3 47 66
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 66 277 (Polychromatic418967fa.accept_9_1_3_7_1_6
  46 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 66 277
  (Polychromatic418967fa.accept_16_13_2_5_1_3336 45 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 66 277 (accept_3_3 44 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  66 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 66 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 42 66 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 66 277 (accept_3_3 41 66 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 66 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 40 66 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 66 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 66 277 (accept_3_3 38 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  66 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 37 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 66 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 36 66 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 66 277 (accept_3_3 35 66 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 66 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 34 66 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 66 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 33 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 66 277 (accept_3_3 32 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  66 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 66 277 (Polychromatic418967fa.accept_17_13_15_5_1_3650 30 66 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 66 277 (accept_3_3 29 66 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 66 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 28 66 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 66 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 66 277 (accept_3_3 26 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  66 277 (Polychromatic418967fa.accept_29_25_8_16_1_16980 25 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 66 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 24 66 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 66 277 (accept_3_3 23 66 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 66 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 22 66 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 66 277
  (Polychromatic418967fa.accept_10_1_6_7_1_710 21 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 66 277 (accept_3_3 20 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  66 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 66 277 (Polychromatic418967fa.accept_13_5_1_4_1_3966 18 66 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 66 277 (accept_3_3 17 66 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 66 277 (Polychromatic418967fa.accept_13_3_1_4_1_945 16 66 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 66 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 66 277 (accept_3_3 14 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  66 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 13 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 66 277 (Polychromatic418967fa.accept_15_12_6_7_1_1353 12 66 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 66 277 (accept_3_3 11 66 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 66 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 10 66 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 66 277
  (Polychromatic418967fa.accept_20_9_6_17_1_1654 9 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 66 277 (accept_3_3 8 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 66
  277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 66 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 6 66 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 66 277 (accept_3_3 5 66 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 66 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 4 66 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 66 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 66
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 66 277 (accept_3_3 2 66 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 66 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 1
  66 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 66
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 65 277 (allA_of_3_1 65 65 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 64 277 (allA_succ_of_accept 63 64 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 63 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 64 277 (accept_3_3 62 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61
  64 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 61 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 64 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 60 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 64 277 (accept_3_3 59 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 64 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 58 64 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 64 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 64 277 (accept_3_3 56 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55
  64 277 (Polychromatic418967fa.accept_13_3_12_4_1_110 55 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 64 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 54 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 64 277 (accept_3_3 53 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 64 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 52 64 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 64 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 51 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 64 277 (accept_3_3 50 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  64 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 49 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 64 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 48 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 64 277 (accept_3_3 47 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 64 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 46 64 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 64 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 64 277 (accept_3_3 44 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  64 277 (Polychromatic418967fa.accept_10_3_4_7_1_353 43 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 64 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 42 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 64 277 (accept_3_3 41 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 64 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 40 64 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 64 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 64 277 (accept_3_3 38 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  64 277 (Polychromatic418967fa.accept_11_4_9_2_1_259 37 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 64 277 (Polychromatic418967fa.accept_23_13_18_1_1_8945 36 64 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 64 277 (accept_3_3 35 64 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 64 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 34 64
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 64 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 64 277 (accept_3_3 32 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  64 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 31 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 64 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 30 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 64 277 (accept_3_3 29 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 64 277 (Polychromatic418967fa.accept_13_2_12_4_1_943 28 64 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 64 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 64 277 (accept_3_3 26 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  64 277 (Polychromatic418967fa.accept_15_10_4_7_1_3127 25 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 64 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 24 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 64 277 (accept_3_3 23 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 64 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 22 64 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 64 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 64 277 (accept_3_3 20 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  64 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 19 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 64 277 (Polychromatic418967fa.accept_11_7_9_2_1_260 18 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 64 277 (accept_3_3 17 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 64 277 (Polychromatic418967fa.accept_13_3_12_4_1_110 16 64 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 64 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 64 277 (accept_3_3 14 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  64 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 13 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 64 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 12 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 64 277 (accept_3_3 11 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 64 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 10 64 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 64 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 64 277 (accept_3_3 8 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 64
  277 (Polychromatic418967fa.accept_11_7_9_2_1_260 7 64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 64 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 6 64 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 64 277 (accept_3_3 5 64 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 64 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 4 64 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 64 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 3 64
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 64 277 (accept_3_3 2 64 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 64 277 (Polychromatic418967fa.accept_10_1_4_7_1_374 1
  64 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 64
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 63 277 (allA_succ_of_accept 62 63 277
  (accept_3_3 62 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 63 277
  (Polychromatic418967fa.accept_17_10_12_5_1_6028 61 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 63 277 (Polychromatic418967fa.accept_11_5_8_2_1_588 60 63 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 63 277 (accept_3_3 59 63 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 63 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 63 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 63 277 (Polychromatic418967fa.accept_12_9_3_1_1_303
  57 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 63 277 (accept_3_3 56
  63 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 63 277
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 55 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 63 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 63 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 63 277 (accept_3_3 53 63 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 63 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 63 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 63 277
  (Polychromatic418967fa.accept_13_12_11_4_1_3111 51 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 63 277 (accept_3_3 50 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49
  63 277 (Polychromatic418967fa.accept_11_5_8_2_1_588 49 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 63 277 (Polychromatic418967fa.accept_22_4_19_13_1_16979 48 63 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 63 277 (accept_3_3 47 63 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 63 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 63 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 63 277
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 45 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 63 277 (accept_3_3 44 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  63 277 (Polychromatic418967fa.accept_17_9_12_5_1_219 43 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 63 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 63 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 63 277 (accept_3_3 41 63 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 63 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 63 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 63 277
  (Polychromatic418967fa.accept_18_3_9_7_1_1839 39 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 63 277 (accept_3_3 38 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  63 277 (Polychromatic418967fa.accept_19_18_6_11_1_7696 37 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 63 277 (Polychromatic418967fa.accept_10_6_3_7_1_2197 36 63 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 63 277 (accept_3_3 35 63 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 63 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 63 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 63 277
  (Polychromatic418967fa.accept_12_9_3_1_1_303 33 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 63 277 (accept_3_3 32 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  63 277 (Polychromatic418967fa.accept_14_3_7_11_1_765 31 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 63 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 63 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 63 277 (accept_3_3 29 63 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 63 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 63 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 63 277
  (Polychromatic418967fa.accept_11_5_8_2_1_588 27 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 63 277 (accept_3_3 26 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  63 277 (Polychromatic418967fa.accept_10_5_3_7_1_1108 25 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 63 277 (Polychromatic418967fa.accept_10_4_3_7_1_1110 24 63 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 63 277 (accept_3_3 23 63 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 63 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 63 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 63 277
  (Polychromatic418967fa.accept_12_9_3_1_1_303 21 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 63 277 (accept_3_3 20 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  63 277 (Polychromatic418967fa.accept_13_6_11_4_1_938 19 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 63 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 63 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 63 277 (accept_3_3 17 63 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 63 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 63 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 63 277
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 15 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 63 277 (accept_3_3 14 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  63 277 (Polychromatic418967fa.accept_19_13_6_11_1_7600 13 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 63 277 (Polychromatic418967fa.accept_13_12_11_4_1_3111 12 63 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 63 277 (accept_3_3 11 63 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 63 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 63 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 63 277
  (Polychromatic418967fa.accept_12_9_3_1_1_303 9 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 63 277 (accept_3_3 8 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 63
  277 (Polychromatic418967fa.accept_13_7_11_4_1_2247 7 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 63 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 63 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 63 277 (accept_3_3 5 63 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 63 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 63 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 63 277
  (Polychromatic418967fa.accept_14_3_7_11_1_765 3 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 63 277 (accept_3_3 2 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 63
  277 (Polychromatic418967fa.accept_16_1_15_5_1_708 1 63 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 63 277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 62 277
  (allA_of_3_1 62 62 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 61 277 (allA_succ_of_accept 60 61 277
  (Polychromatic418967fa.accept_13_8_9_4_1_1552 60 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 61 277 (accept_3_3 59 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58
  61 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 58 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 61 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 57 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 61 277 (accept_3_3 56 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 61 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 55 61 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 61 277
  (Polychromatic418967fa.accept_10_4_1_7_1_371 54 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 61 277 (accept_3_3 53 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  61 277 (Polychromatic418967fa.accept_21_10_19_4_1_8121 52 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 61 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 51 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 61 277 (accept_3_3 50 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 61 277 (Polychromatic418967fa.accept_16_1_13_5_1_2280 49 61 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 61 277
  (Polychromatic418967fa.accept_7_6_5_4_1_297 48 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 61 277 (accept_3_3 47 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  61 277 (Polychromatic418967fa.accept_10_6_1_7_1_342 46 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 61 277 (Polychromatic418967fa.accept_13_6_9_4_1_2288 45 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 61 277 (accept_3_3 44 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 61 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 43 61 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 61 277
  (Polychromatic418967fa.accept_16_10_13_5_1_3292 42 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 61 277 (accept_3_3 41 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  61 277 (Polychromatic418967fa.accept_15_10_1_7_1_5207 40 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 61 277 (Polychromatic418967fa.accept_15_9_1_7_1_1350 39 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 61 277 (accept_3_3 38 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 61 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 37 61 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 61 277
  (Polychromatic418967fa.accept_7_1_5_4_1_134 36 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 61 277 (accept_3_3 35 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  61 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 34 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 61 277 (Polychromatic418967fa.accept_13_7_9_4_1_918 33 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 61 277 (accept_3_3 32 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 61 277 (Polychromatic418967fa.accept_13_5_9_4_1_441 31 61 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 61 277
  (Polychromatic418967fa.accept_7_2_5_4_1_115 30 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 61 277 (accept_3_3 29 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  61 277 (Polychromatic418967fa.accept_21_7_19_4_1_4956 28 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 61 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 27 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 61 277 (accept_3_3 26 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 61 277 (Polychromatic418967fa.accept_15_10_1_7_1_5207 25 61 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 61 277
  (Polychromatic418967fa.accept_10_4_1_7_1_371 24 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 61 277 (accept_3_3 23 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  61 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 22 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 61 277 (Polychromatic418967fa.accept_13_8_9_4_1_1552 21 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 61 277 (accept_3_3 20 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 61 277 (Polychromatic418967fa.accept_13_6_9_4_1_2288 19 61 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 61 277
  (Polychromatic418967fa.accept_13_5_9_4_1_441 18 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 61 277 (accept_3_3 17 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  61 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 16 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 61 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 15 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 61 277 (accept_3_3 14 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 61 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 13 61 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 61 277
  (Polychromatic418967fa.accept_17_12_10_5_1_4756 12 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 61 277 (accept_3_3 11 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  61 277 (Polychromatic418967fa.accept_15_10_1_7_1_5207 10 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 61 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 9 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 61 277 (accept_3_3 8 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 61 277 (Polychromatic418967fa.accept_13_7_9_4_1_918 7 61 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 61 277
  (Polychromatic418967fa.accept_7_6_5_4_1_297 6 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 61 277 (accept_3_3 5 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 61
  277 (Polychromatic418967fa.accept_10_4_1_7_1_371 4 61 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 61 277 (Polychromatic418967fa.accept_19_3_4_11_1_469 3 61 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 61 277 (accept_3_3 2 61 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 61 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 1 61 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 61 277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 60 277 (allA_succ_of_accept 59 60 277 (accept_3_3 59 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 60 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 58 60 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 60 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 57 60 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 60 277 (accept_3_3 56 60 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 60 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 55
  60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 60 277
  (Polychromatic418967fa.accept_21_12_18_4_1_4955 54 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 60 277 (accept_3_3 53 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  60 277 (Polychromatic418967fa.accept_11_8_5_2_1_1629 52 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 60 277 (Polychromatic418967fa.accept_13_12_8_4_1_3099 51 60 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 60 277 (accept_3_3 50 60 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 60 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 49 60 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 60 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 48 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 60 277 (accept_3_3 47 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  60 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 46 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 60 277 (Polychromatic418967fa.accept_18_9_6_7_1_6719 45 60 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 60 277 (accept_3_3 44 60 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 60 277 (Polychromatic418967fa.accept_14_1_4_11_1_3036 43 60 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 60 277
  (Polychromatic418967fa.accept_16_10_12_5_1_2254 42 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 60 277 (accept_3_3 41 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  60 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 40 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 60 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 39 60 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 60 277 (accept_3_3 38 60 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 60 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 37 60 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 60 277
  (Polychromatic418967fa.accept_13_10_8_4_1_3098 36 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 60 277 (accept_3_3 35 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  60 277 (Polychromatic418967fa.accept_21_13_18_4_1_11181 34 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 60 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 33 60 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 60 277 (accept_3_3 32 60 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 60 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 31 60 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 60 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 30 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 60 277 (accept_3_3 29 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  60 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 28 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 60 277 (Polychromatic418967fa.accept_18_9_6_7_1_6719 27 60 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 60 277 (accept_3_3 26 60 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 60 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 25 60 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 60 277
  (Polychromatic418967fa.accept_13_11_8_4_1_3950 24 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 60 277 (accept_3_3 23 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  60 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 22 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 60 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 21 60 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 60 277 (accept_3_3 20 60 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 60 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 19 60 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 60 277
  (Polychromatic418967fa.accept_19_18_3_11_1_6066 18 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 60 277 (accept_3_3 17 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  60 277 (Polychromatic418967fa.accept_24_16_12_13_1_1854 16 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 60 277 (Polychromatic418967fa.accept_14_1_4_11_1_3036 15 60 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 60 277 (accept_3_3 14 60 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 60 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 13 60 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 60 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 12 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 60 277 (accept_3_3 11 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  60 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 10 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 60 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 9 60 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 60 277 (accept_3_3 8 60 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 60 277 (Polychromatic418967fa.accept_14_7_4_11_1_3038 7 60 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 60 277
  (Polychromatic418967fa.accept_21_6_18_4_1_4952 6 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 60 277 (accept_3_3 5 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 60
  277 (Polychromatic418967fa.accept_9_4_6_7_1_286 4 60 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 60 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 3 60 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 60 277 (accept_3_3 2 60 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 60 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 1 60 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 60 277))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 59 277 (allA_of_3_1 59 59 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 58 277
  (allA_succ_of_accept 57 58 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 57 58 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 58 277 (accept_3_3 56 58 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 58 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 58 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 58 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 54
  58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 58 277 (accept_3_3 53 58
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 58 277
  (Polychromatic418967fa.accept_12_4_10_1_1_706 52 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 58 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 58 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 58 277 (accept_3_3 50 58 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 58 277 (Polychromatic418967fa.accept_10_9_8_7_1_714 49 58 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 58 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 48
  58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 58 277 (accept_3_3 47 58
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 58 277 (Polychromatic418967fa.accept_9_1_4_7_1_7
  46 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 58 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 58 277 (accept_3_3 44 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  58 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 58 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 42 58 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 58 277 (accept_3_3 41 58 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 58 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 40 58 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 58 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 58 277 (accept_3_3 38 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  58 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 37 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 58 277 (Polychromatic418967fa.accept_13_10_6_4_1_1583 36 58 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 58 277 (accept_3_3 35 58 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 58 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 34 58 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 58 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 58 277 (accept_3_3 32 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  58 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 58 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 30 58 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 58 277 (accept_3_3 29 58 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 58 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 28 58 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 58 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 58 277 (accept_3_3 26 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  58 277 (Polychromatic418967fa.accept_10_5_8_7_1_2174 25 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 58 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 24 58 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 58 277 (accept_3_3 23 58 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 58 277 (Polychromatic418967fa.accept_13_9_6_4_1_2243 22 58 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 58 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 58 277 (accept_3_3 20 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  58 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 58 277 (Polychromatic418967fa.accept_13_5_6_4_1_1582 18 58 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 58 277 (accept_3_3 17 58 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 58 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 16 58 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 58 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 58 277 (accept_3_3 14 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  58 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 13 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 58 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 12 58 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 58 277 (accept_3_3 11 58 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 58 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 10 58 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 58 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 58 277 (accept_3_3 8 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 58
  277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 58 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 58 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 6 58 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 58 277 (accept_3_3 5 58 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 58 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 4 58 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 58 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 58
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 58 277 (accept_3_3 2 58 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 58 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 1 58
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 58
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 57 277 (allA_succ_of_accept 56 57 277
  (accept_3_3 56 57 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 57 277
  (Polychromatic418967fa.accept_9_1_3_7_1_6 55 57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 57 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 54 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 57 277 (accept_3_3 53 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 57 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 57 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 57 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 51
  57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 57 277 (accept_3_3 50 57
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 57 277
  (Polychromatic418967fa.accept_9_4_3_7_1_296 49 57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 57 277 (Polychromatic418967fa.accept_13_9_5_4_1_1591 48 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 57 277 (accept_3_3 47 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 57 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 57 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 57 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 45
  57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 57 277 (accept_3_3 44 57
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 57 277
  (Polychromatic418967fa.accept_16_11_9_5_1_4412 43 57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 57 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 42 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 57 277 (accept_3_3 41 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 57 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 57 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 57 277 (Polychromatic418967fa.accept_12_3_9_1_1_290
  39 57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 57 277 (accept_3_3 38
  57 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 57 277
  (Polychromatic418967fa.accept_9_1_3_7_1_6 37 57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 57 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 36 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 57 277 (accept_3_3 35 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 57 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 57 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 57 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 33
  57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 57 277 (accept_3_3 32 57
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 57 277
  (Polychromatic418967fa.accept_7_3_1_4_1_121 31 57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 57 277 (Polychromatic418967fa.accept_16_14_9_5_1_4388 30 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 57 277 (accept_3_3 29 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 57 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 57 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 57 277 (Polychromatic418967fa.accept_12_3_9_1_1_290
  27 57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 57 277 (accept_3_3 26
  57 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 57 277
  (Polychromatic418967fa.accept_13_12_5_4_1_3133 25 57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 57 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 24 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 57 277 (accept_3_3 23 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 57 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 57 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 57 277 (Polychromatic418967fa.accept_15_6_12_7_1_1360
  21 57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 57 277 (accept_3_3 20
  57 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 57 277
  (Polychromatic418967fa.accept_7_5_1_4_1_122 19 57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 57 277 (Polychromatic418967fa.accept_14_4_1_11_1_5026 18 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 57 277 (accept_3_3 17 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 57 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 57 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 57 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 15
  57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 57 277 (accept_3_3 14 57
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 57 277
  (Polychromatic418967fa.accept_9_4_3_7_1_296 13 57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 57 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 12 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 57 277 (accept_3_3 11 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 57 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 57 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 57 277 (Polychromatic418967fa.accept_13_9_5_4_1_1591 9
  57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 57 277 (accept_3_3 8 57 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 57 277
  (Polychromatic418967fa.accept_31_7_26_29_1_16978 7 57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 57 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 6 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 57 277 (accept_3_3 5 57 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 57 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 57 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 57 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 3
  57 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 57 277 (accept_3_3 2 57 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 57 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 1 57
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 57
  277))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 56 277 (allA_of_3_1 56 56 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allB_succ 55 277 (allA_succ_of_accept 54 55 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 54 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 55 277 (accept_3_3 53 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52
  55 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 52 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 55 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 51 55 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 55 277 (accept_3_3 50 55 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 55 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 49 55 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 55 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 48 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 55 277 (accept_3_3 47 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  55 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 55 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 45 55 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 55 277 (accept_3_3 44 55 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 55 277 (Polychromatic418967fa.accept_10_3_5_7_1_330 43 55 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 55 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 42 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 55 277 (accept_3_3 41 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  55 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 40 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 55 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 39 55 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 55 277 (accept_3_3 38 55 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 55 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 37 55 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 55 277
  (Polychromatic418967fa.accept_22_14_11_13_1_13934 36 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 55 277 (accept_3_3 35 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 55 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 55 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 55 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 33 55 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 55 277 (accept_3_3 32 55 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 55 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 31
  55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 55 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 30 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 55 277 (accept_3_3 29 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  55 277 (Polychromatic418967fa.accept_10_8_5_7_1_358 28 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 55 277 (Polychromatic418967fa.accept_13_1_3_4_1_925 27 55 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 55 277 (accept_3_3 26 55 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 55 277 (Polychromatic418967fa.accept_13_12_3_4_1_928 25 55 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 55 277
  (Polychromatic418967fa.accept_7_3_6_4_1_30 24 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 55 277 (accept_3_3 23 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  55 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 55 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 21 55 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 55 277 (accept_3_3 20 55 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 55 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 19 55 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 55 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 55 277 (accept_3_3 17 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  55 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 16 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 55 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 15 55 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 55 277 (accept_3_3 14 55 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 55 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 13 55 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 55 277
  (Polychromatic418967fa.accept_7_5_6_4_1_117 12 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 55 277 (accept_3_3 11 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  55 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 55 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 9 55 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 55 277 (accept_3_3 8 55 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 55 277 (Polychromatic418967fa.accept_13_7_3_4_1_459 7 55 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 55 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 55 277 (accept_3_3 5 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 55
  277 (Polychromatic418967fa.accept_9_4_1_7_1_293 4 55 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 55 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 3 55 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 55 277 (accept_3_3 2 55 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 55 277 (Polychromatic418967fa.accept_13_1_3_4_1_925 1 55 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 55 277)))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 54 277 (allA_succ_of_accept 53 54 277 (accept_3_3 53 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 54 277 (Polychromatic418967fa.accept_10_2_4_7_1_352 52 54 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 54 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 54 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 54 277 (accept_3_3 50 54 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 54 277 (Polychromatic418967fa.accept_16_1_6_5_1_4385
  49 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 54 277
  (Polychromatic418967fa.accept_7_6_5_4_1_297 48 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 54 277 (accept_3_3 47 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  54 277 (Polychromatic418967fa.accept_15_1_9_7_1_3130 46 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 54 277 (Polychromatic418967fa.accept_11_1_10_2_1_58 45 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 54 277 (accept_3_3 44 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 54 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 54 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 54 277
  (Polychromatic418967fa.accept_10_2_4_7_1_352 42 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 54 277 (accept_3_3 41 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  54 277 (Polychromatic418967fa.accept_17_6_3_5_1_3657 40 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 54 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 54 277 (accept_3_3 38 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 54 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 37 54 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 54 277
  (Polychromatic418967fa.accept_7_1_5_4_1_134 36 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 54 277 (accept_3_3 35 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  54 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 34 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 54 277 (Polychromatic418967fa.accept_10_3_4_7_1_353 33 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 54 277 (accept_3_3 32 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 54 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 54 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 54 277
  (Polychromatic418967fa.accept_7_2_5_4_1_115 30 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 54 277 (accept_3_3 29 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  54 277 (Polychromatic418967fa.accept_15_13_9_7_1_2194 28 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 54 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 54 277 (accept_3_3 26 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 54 277 (Polychromatic418967fa.accept_13_12_2_4_1_3131 25 54 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 54 277
  (Polychromatic418967fa.accept_13_11_2_4_1_1590 24 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 54 277 (accept_3_3 23 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  54 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 22 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 54 277 (Polychromatic418967fa.accept_10_1_4_7_1_374 21 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 54 277 (accept_3_3 20 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 54 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 54 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 54 277
  (Polychromatic418967fa.accept_13_5_2_4_1_3955 18 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 54 277 (accept_3_3 17 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  54 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 16 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 54 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 54 277 (accept_3_3 14 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 54 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 13 54 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 54 277
  (Polychromatic418967fa.accept_10_2_4_7_1_352 12 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 54 277 (accept_3_3 11 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  54 277 (Polychromatic418967fa.accept_33_10_21_13_1_16977 10 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 54 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 9 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 54 277 (accept_3_3 8 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 54 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 54 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 54 277
  (Polychromatic418967fa.accept_7_6_5_4_1_297 6 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 54 277 (accept_3_3 5 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 54
  277 (Polychromatic418967fa.accept_16_4_6_5_1_2245 4 54 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 54 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 54 277 (accept_3_3 2 54 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 54 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 1 54 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 54
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 53 277 (allA_of_3_1 53 53 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allB_succ 52 277 (allA_succ_of_accept 51 52 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 51 52
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 52 277 (accept_3_3 50 52 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 52 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 49
  52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 52 277
  (Polychromatic418967fa.accept_7_6_3_4_1_294 48 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 52 277 (accept_3_3 47 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  52 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 46 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 52 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 45 52 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 52 277 (accept_3_3 44 52 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 52 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 43 52 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 52 277
  (Polychromatic418967fa.accept_20_2_12_17_1_5547 42 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 52 277 (accept_3_3 41 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  52 277 (Polychromatic418967fa.accept_16_8_4_5_1_4379 40 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 52 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 39 52 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 52 277 (accept_3_3 38 52 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 52 277 (Polychromatic418967fa.accept_18_1_16_7_1_2897 37 52 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 52 277
  (Polychromatic418967fa.accept_7_1_3_4_1_128 36 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 52 277 (accept_3_3 35 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  52 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 34 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 52 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 33 52 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 52 277 (accept_3_3 32 52 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 52 277 (Polychromatic418967fa.accept_16_15_4_5_1_1411 31 52 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 52 277
  (Polychromatic418967fa.accept_23_7_6_1_1_16976 30 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 52 277 (accept_3_3 29 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  52 277 (Polychromatic418967fa.accept_16_12_4_5_1_2273 28 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 52 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 27 52 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 52 277 (accept_3_3 26 52 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 52 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 25 52 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 52 277
  (Polychromatic418967fa.accept_10_4_2_7_1_373 24 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 52 277 (accept_3_3 23 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  52 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 22 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 52 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 21 52 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 52 277 (accept_3_3 20 52 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 52 277 (Polychromatic418967fa.accept_10_9_2_7_1_1096 19 52 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 52 277
  (Polychromatic418967fa.accept_23_18_6_1_1_16975 18 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 52 277 (accept_3_3 17 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  52 277 (Polychromatic418967fa.accept_11_5_8_2_1_588 16 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 52 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 15 52 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 52 277 (accept_3_3 14 52 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 52 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 13 52 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 52 277
  (Polychromatic418967fa.accept_16_12_4_5_1_2273 12 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 52 277 (accept_3_3 11 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  52 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 10 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 52 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 9 52 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 52 277 (accept_3_3 8 52 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 52 277 (Polychromatic418967fa.accept_14_7_10_11_1_8112 7 52 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 52 277
  (Polychromatic418967fa.accept_7_6_3_4_1_294 6 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 52 277 (accept_3_3 5 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 52
  277 (Polychromatic418967fa.accept_10_4_2_7_1_373 4 52 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 52 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 3 52 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 52 277 (accept_3_3 2 52 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 52 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 1 52 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 52 277))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 51 277 (allA_succ_of_accept 50 51 277 (accept_3_3 50 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 51 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 49 51 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 51 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 48 51 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 51 277 (accept_3_3 47 51 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 51 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 46
  51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 51 277
  (Polychromatic418967fa.accept_12_9_3_1_1_303 45 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 51 277 (accept_3_3 44 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  51 277 (Polychromatic418967fa.accept_15_13_6_7_1_1369 43 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 51 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 51 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 51 277 (accept_3_3 41 51 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 51 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 51 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 51 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 39 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 51 277 (accept_3_3 38 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  51 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 37 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 51 277 (Polychromatic418967fa.accept_10_6_1_7_1_342 36 51 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 51 277 (accept_3_3 35 51 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 51 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 51 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 51 277
  (Polychromatic418967fa.accept_7_5_2_4_1_126 33 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 51 277 (accept_3_3 32 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  51 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 31 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 51 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 51 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 51 277 (accept_3_3 29 51 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 51 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 51 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 51 277
  (Polychromatic418967fa.accept_7_6_2_4_1_291 27 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 51 277 (accept_3_3 26 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  51 277 (Polychromatic418967fa.accept_19_6_13_11_1_7495 25 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 51 277 (Polychromatic418967fa.accept_10_4_1_7_1_371 24 51 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 51 277 (accept_3_3 23 51 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 51 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 51 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 51 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 21 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 51 277 (accept_3_3 20 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  51 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 19 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 51 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 51 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 51 277 (accept_3_3 17 51 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 51 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 51 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 51 277
  (Polychromatic418967fa.accept_13_2_12_4_1_943 15 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 51 277 (accept_3_3 14 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  51 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 13 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 51 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 12 51 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 51 277 (accept_3_3 11 51 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 51 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 51 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 51 277
  (Polychromatic418967fa.accept_11_9_7_2_1_1068 9 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 51 277 (accept_3_3 8 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 51
  277 (Polychromatic418967fa.accept_13_7_12_4_1_450 7 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 51 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 51 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 51 277 (accept_3_3 5 51 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 51 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 51 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 51 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 3 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 51 277 (accept_3_3 2 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 51
  277 (Polychromatic418967fa.accept_9_1_6_7_1_285 1 51 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 51 277))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 50 277 (allA_of_3_1 50 50 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allB_succ 49 277 (allA_succ_of_accept 48 49 277
  (Polychromatic418967fa.accept_9_3_4_7_1_89 48 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 49 277 (accept_3_3 47 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46
  49 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 46 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 49 277 (Polychromatic418967fa.accept_13_6_10_4_1_957 45 49 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 49 277 (accept_3_3 44 49 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 49 277 (Polychromatic418967fa.accept_21_1_7_4_1_4947 43 49 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 49 277
  (Polychromatic418967fa.accept_9_6_4_7_1_300 42 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 49 277 (accept_3_3 41 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  49 277 (Polychromatic418967fa.accept_13_1_10_4_1_954 40 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 49 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 39 49 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 49 277 (accept_3_3 38 49 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 49 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 37 49 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 49 277
  (Polychromatic418967fa.accept_8_4_1_5_1_186 36 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 49 277 (accept_3_3 35 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  49 277 (Polychromatic418967fa.accept_13_8_10_4_1_2270 34 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 49 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 33 49 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 49 277 (accept_3_3 32 49 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 49 277 (Polychromatic418967fa.accept_13_5_10_4_1_1564 31 49 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 49 277
  (Polychromatic418967fa.accept_9_3_4_7_1_89 30 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 49 277 (accept_3_3 29 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  49 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 28 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 49 277 (Polychromatic418967fa.accept_13_1_10_4_1_954 27 49 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 49 277 (accept_3_3 26 49 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 49 277 (Polychromatic418967fa.accept_15_10_4_7_1_3127 25 49 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 49 277
  (Polychromatic418967fa.accept_9_6_4_7_1_300 24 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 49 277 (accept_3_3 23 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  49 277 (Polychromatic418967fa.accept_10_2_9_7_1_720 22 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 49 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 21 49 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 49 277 (accept_3_3 20 49 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 49 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 19 49 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 49 277
  (Polychromatic418967fa.accept_10_8_9_7_1_1118 18 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 49 277 (accept_3_3 17 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  49 277 (Polychromatic418967fa.accept_21_16_7_4_1_3448 16 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 49 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 15 49 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 49 277 (accept_3_3 14 49 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 49 277 (Polychromatic418967fa.accept_16_13_1_5_1_5469 13 49 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 49 277
  (Polychromatic418967fa.accept_8_4_1_5_1_186 12 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 49 277 (accept_3_3 11 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  49 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 10 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 49 277 (Polychromatic418967fa.accept_16_9_1_5_1_2282 9 49 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 49 277 (accept_3_3 8 49 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 49 277 (Polychromatic418967fa.accept_13_7_10_4_1_919 7 49 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 49 277
  (Polychromatic418967fa.accept_9_6_4_7_1_300 6 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 49 277 (accept_3_3 5 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 49
  277 (Polychromatic418967fa.accept_8_4_1_5_1_186 4 49 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 49 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 3 49 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 49 277 (accept_3_3 2 49 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 49 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 1 49 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 49 277))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  48 277 (allA_succ_of_accept 47 48 277 (accept_3_3 47 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 48 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 46 48 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 48 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 45 48 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 48 277 (accept_3_3 44 48 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 48 277 (Polychromatic418967fa.accept_17_9_14_5_1_1555
  43 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 48 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 42 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 48 277 (accept_3_3 41 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40
  48 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 40 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 48 277 (Polychromatic418967fa.accept_10_9_8_7_1_714 39 48 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 48 277 (accept_3_3 38 48 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 48 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 37 48 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 48 277
  (Polychromatic418967fa.accept_17_2_14_5_1_2575 36 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 48 277 (accept_3_3 35 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  48 277 (Polychromatic418967fa.accept_13_8_9_4_1_1552 34 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 48 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 33 48 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 48 277 (accept_3_3 32 48 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 48 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 31 48 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 48 277
  (Polychromatic418967fa.accept_7_2_6_4_1_29 30 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 48 277 (accept_3_3 29 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  48 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 28 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 48 277 (Polychromatic418967fa.accept_15_12_3_7_1_4123 27 48 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 48 277 (accept_3_3 26 48 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 48 277 (Polychromatic418967fa.accept_10_5_8_7_1_2174 25 48 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 48 277
  (Polychromatic418967fa.accept_7_3_6_4_1_30 24 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 48 277 (accept_3_3 23 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  48 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 22 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 48 277 (Polychromatic418967fa.accept_13_8_9_4_1_1552 21 48 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 48 277 (accept_3_3 20 48 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 48 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 19 48 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 48 277
  (Polychromatic418967fa.accept_13_5_9_4_1_441 18 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 48 277 (accept_3_3 17 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  48 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 16 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 48 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 15 48 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 48 277 (accept_3_3 14 48 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 48 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 13 48 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 48 277
  (Polychromatic418967fa.accept_7_5_6_4_1_117 12 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 48 277 (accept_3_3 11 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  48 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 10 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 48 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 9 48 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 48 277 (accept_3_3 8 48 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 48 277 (Polychromatic418967fa.accept_13_7_9_4_1_918 7 48 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 48 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 6 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 48 277 (accept_3_3 5 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 48
  277 (Polychromatic418967fa.accept_9_4_3_7_1_296 4 48 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 48 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 3 48 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 48 277 (accept_3_3 2 48 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 48 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 1 48 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 48 277)))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  47 277 (allA_of_3_1 47 47 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 46 277 (allA_succ_of_accept 45 46
  277 (Polychromatic418967fa.accept_6_3_4_1_1_8 45 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 46 277 (accept_3_3 44 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43
  46 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 46 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 42 46 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 46 277 (accept_3_3 41 46 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 46 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 40 46 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 46 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 46 277 (accept_3_3 38 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  46 277 (Polychromatic418967fa.accept_13_11_7_4_1_1561 37 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 46 277 (Polychromatic418967fa.accept_13_10_7_4_1_2262 36 46 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 46 277 (accept_3_3 35 46 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 46 277 (Polychromatic418967fa.accept_25_9_21_2_1_16974 34 46
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 46 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 46 277 (accept_3_3 32 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  46 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 46 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 30 46 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 46 277 (accept_3_3 29 46 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 46 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 28 46 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 46 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 46 277 (accept_3_3 26 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  46 277 (Polychromatic418967fa.accept_13_12_7_4_1_3124 25 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 46 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 24 46 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 46 277 (accept_3_3 23 46 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 46 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 22 46 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 46 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 46 277 (accept_3_3 20 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  46 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 46 277 (Polychromatic418967fa.accept_19_18_8_11_1_7663 18 46 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 46 277 (accept_3_3 17 46 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 46 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 16 46 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 46 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 46 277 (accept_3_3 14 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  46 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 13 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 46 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 12 46 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 46 277 (accept_3_3 11 46 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 46 277 (Polychromatic418967fa.accept_13_10_7_4_1_2262 10 46 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 46 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 46 277 (accept_3_3 8 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 46
  277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 46 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 46 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 6 46 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 46 277 (accept_3_3 5 46 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 46 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 4 46 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 46 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 46
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 46 277 (accept_3_3 2 46 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 46 277 (Polychromatic418967fa.accept_10_1_6_7_1_710 1
  46 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 46
  277)))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 45 277 (allA_succ_of_accept 44 45 277 (accept_3_3 44 45
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 45 277
  (Polychromatic418967fa.accept_7_1_3_4_1_128 43 45 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 45 277 (Polychromatic418967fa.accept_10_2_5_7_1_1124 42 45 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 45 277 (accept_3_3 41 45 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 45 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 45 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 45 277 (Polychromatic418967fa.accept_12_3_9_1_1_290
  39 45 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 45 277 (accept_3_3 38
  45 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 45 277
  (Polychromatic418967fa.accept_13_11_6_4_1_3121 37 45 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 45 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 36 45 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 45 277 (accept_3_3 35 45 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 45 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 45 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 45 277 (Polychromatic418967fa.accept_10_3_5_7_1_330
  33 45 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 45 277 (accept_3_3 32
  45 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 45 277
  (Polychromatic418967fa.accept_13_5_6_4_1_1582 31 45 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 45 277 (Polychromatic418967fa.accept_20_10_5_17_1_8556 30 45 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 45 277 (accept_3_3 29 45 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 45 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 45 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 45 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 27
  45 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 45 277 (accept_3_3 26 45
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 45 277
  (Polychromatic418967fa.accept_11_3_1_2_1_1063 25 45 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 45 277 (Polychromatic418967fa.accept_13_11_6_4_1_3121 24 45 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 45 277 (accept_3_3 23 45 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 45 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 45 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 45 277 (Polychromatic418967fa.accept_11_10_1_2_1_1624
  21 45 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 45 277 (accept_3_3 20
  45 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 45 277
  (Polychromatic418967fa.accept_25_19_20_2_1_15227 19 45 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 45 277 (Polychromatic418967fa.accept_10_8_5_7_1_358 18 45 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 45 277 (accept_3_3 17 45 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 45 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 45 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 45 277
  (Polychromatic418967fa.accept_7_1_3_4_1_128 15 45 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 45 277 (accept_3_3 14 45 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  45 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 13 45 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 45 277 (Polychromatic418967fa.accept_10_2_5_7_1_1124 12 45 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 45 277 (accept_3_3 11 45 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 45 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 45 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 45 277
  (Polychromatic418967fa.accept_13_9_6_4_1_2243 9 45 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 45 277 (accept_3_3 8 45 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 45
  277 (Polychromatic418967fa.accept_13_7_6_4_1_933 7 45 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 45 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 6 45 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 45 277 (accept_3_3 5 45 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 45 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 45 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 45 277 (Polychromatic418967fa.accept_10_3_5_7_1_330 3
  45 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 45 277 (accept_3_3 2 45 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 45 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 1
  45 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 45
  277))))))))))))))))))))))))))))))))))))))))))))) (allB_succ 44 277 (allA_of_3_1 44 44 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allB_succ 43 277 (allA_succ_of_accept 42 43 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 43 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 43 277 (accept_3_3 41 43 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 43 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 40
  43 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 43 277
  (Polychromatic418967fa.accept_15_9_13_7_1_1361 39 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 43 277 (accept_3_3 38 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  43 277 (Polychromatic418967fa.accept_25_12_18_2_1_15196 37 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 43 277 (Polychromatic418967fa.accept_10_6_3_7_1_2197 36 43 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 43 277 (accept_3_3 35 43 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 43 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 43 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 43 277
  (Polychromatic418967fa.accept_7_5_1_4_1_122 33 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 43 277 (accept_3_3 32 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  43 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 31 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 43 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 43 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 43 277 (accept_3_3 29 43 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 43 277 (Polychromatic418967fa.accept_21_7_1_4_1_4985 28 43 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 43 277
  (Polychromatic418967fa.accept_23_4_20_1_1_16973 27 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 43 277 (accept_3_3 26 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  43 277 (Polychromatic418967fa.accept_10_5_3_7_1_1108 25 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 43 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 24 43 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 43 277 (accept_3_3 23 43 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 43 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 43 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 43 277
  (Polychromatic418967fa.accept_15_6_13_7_1_222 21 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 43 277 (accept_3_3 20 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  43 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 19 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 43 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 43 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 43 277 (accept_3_3 17 43 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 43 277 (Polychromatic418967fa.accept_10_6_3_7_1_2197 16 43 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 43 277
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 15 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 43 277 (accept_3_3 14 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  43 277 (Polychromatic418967fa.accept_17_13_9_5_1_6022 13 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 43 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 12 43 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 43 277 (accept_3_3 11 43 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 43 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 43 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 43 277
  (Polychromatic418967fa.accept_15_9_13_7_1_1361 9 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 43 277 (accept_3_3 8 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 43
  277 (Polychromatic418967fa.accept_16_7_11_5_1_4402 7 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 43 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 43 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 43 277 (accept_3_3 5 43 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 43 277 (Polychromatic418967fa.accept_10_4_3_7_1_1110 4 43 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 43 277
  (Polychromatic418967fa.accept_7_3_1_4_1_121 3 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 43 277 (accept_3_3 2 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 43
  277 (Polychromatic418967fa.accept_11_1_10_2_1_58 1 43 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 43 277))))))))))))))))))))))))))))))))))))))))))) (allB_succ 42 277 (allA_succ_of_accept 41 42 277
  (accept_3_3 41 42 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 42 277
  (Polychromatic418967fa.accept_9_4_6_7_1_286 40 42 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 42 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 42 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 42 277 (accept_3_3 38 42 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 42 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 37 42 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 42 277 (Polychromatic418967fa.accept_15_6_12_7_1_1360
  36 42 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 42 277 (accept_3_3 35
  42 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 42 277
  (Polychromatic418967fa.accept_10_4_2_7_1_373 34 42 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 42 277 (Polychromatic418967fa.accept_13_7_3_4_1_459 33 42 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 42 277 (accept_3_3 32 42 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 42 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 42 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 42 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 30
  42 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 42 277 (accept_3_3 29 42
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 42 277
  (Polychromatic418967fa.accept_9_1_6_7_1_285 28 42 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 42 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 42 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 42 277 (accept_3_3 26 42 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 42 277 (Polychromatic418967fa.accept_10_5_2_7_1_345 25 42 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 42 277 (Polychromatic418967fa.accept_10_4_2_7_1_373
  24 42 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 42 277 (accept_3_3 23
  42 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 42 277
  (Polychromatic418967fa.accept_9_4_6_7_1_286 22 42 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 42 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 21 42 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 42 277 (accept_3_3 20 42 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 42 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 42 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 42 277 (Polychromatic418967fa.accept_11_7_9_2_1_260
  18 42 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 42 277 (accept_3_3 17
  42 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 42 277
  (Polychromatic418967fa.accept_19_16_4_11_1_11756 16 42 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 42 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 42 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 42 277 (accept_3_3 14 42 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 42 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 13 42 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 42 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 12 42 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 42 277 (accept_3_3 11 42 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  42 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 10 42 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 42 277 (Polychromatic418967fa.accept_10_9_2_7_1_1096 9 42 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 42 277 (accept_3_3 8 42 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 42 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 42 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 42 277
  (Polychromatic418967fa.accept_15_6_12_7_1_1360 6 42 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 42 277 (accept_3_3 5 42 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 42
  277 (Polychromatic418967fa.accept_9_4_6_7_1_286 4 42 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 42 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 42 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 42 277 (accept_3_3 2 42 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 42 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 1 42 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 42 277)))))))))))))))))))))))))))))))))))))))))) (allB_succ 41 277
  (allA_of_3_1 41 41 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 40 277 (allA_succ_of_accept 39 40 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 40 277 (accept_3_3 38 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37
  40 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 37 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 40 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 36 40 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 40 277 (accept_3_3 35 40 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 40 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 34 40 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 40 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 40 277 (accept_3_3 32 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  40 277 (Polychromatic418967fa.accept_11_9_7_2_1_1068 31 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 40 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 30 40 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 40 277 (accept_3_3 29 40 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 40 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 28 40 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 40 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 40 277 (accept_3_3 26 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  40 277 (Polychromatic418967fa.accept_23_2_17_1_1_16972 25 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 40 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 24 40 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 40 277 (accept_3_3 23 40 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 40 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 22 40 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 40 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 40 277 (accept_3_3 20 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  40 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 19 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 40 277 (Polychromatic418967fa.accept_13_5_1_4_1_3966 18 40 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 40 277 (accept_3_3 17 40 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 40 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 16 40 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 40 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 40 277 (accept_3_3 14 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  40 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 13 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 40 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 12 40 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 40 277 (accept_3_3 11 40 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 40 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 10 40 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 40 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 40 277 (accept_3_3 8 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 40
  277 (Polychromatic418967fa.accept_21_7_19_4_1_4956 7 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 40 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 6 40 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 40 277 (accept_3_3 5 40 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 40 277 (Polychromatic418967fa.accept_15_4_10_7_1_1356 4 40 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 40 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 40 277 (accept_3_3 2 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 40
  277 (Polychromatic418967fa.accept_7_1_5_4_1_134 1 40 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 40 277)))))))))))))))))))))))))))))))))))))))) (allB_succ 39 277 (allA_succ_of_accept 38 39 277 (accept_3_3
  38 39 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 39 277
  (Polychromatic418967fa.accept_9_1_3_7_1_6 37 39 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 39 277 (Polychromatic418967fa.accept_20_16_19_17_1_723 36 39 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 39 277 (accept_3_3 35 39 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 39 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 39 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 39 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 33
  39 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 39 277 (accept_3_3 32 39
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 39 277
  (Polychromatic418967fa.accept_9_4_3_7_1_296 31 39 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 39 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 39 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 39 277 (accept_3_3 29 39 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 39 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 39 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 39 277 (Polychromatic418967fa.accept_16_11_7_5_1_4364
  27 39 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 39 277 (accept_3_3 26
  39 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 39 277
  (Polychromatic418967fa.accept_19_6_1_11_1_7579 25 39 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 39 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 24 39 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 39 277 (accept_3_3 23 39 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 39 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 39 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 39 277 (Polychromatic418967fa.accept_12_9_3_1_1_303
  21 39 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 39 277 (accept_3_3 20
  39 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 39 277
  (Polychromatic418967fa.accept_9_1_3_7_1_6 19 39 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 39 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 39 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 39 277 (accept_3_3 17 39 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 39 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 39 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 39 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 15
  39 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 39 277 (accept_3_3 14 39
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 39 277
  (Polychromatic418967fa.accept_9_4_3_7_1_296 13 39 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 39 277 (Polychromatic418967fa.accept_10_2_9_7_1_720 12 39 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 39 277 (accept_3_3 11 39 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 39 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 39 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 39 277 (Polychromatic418967fa.accept_12_9_3_1_1_303 9
  39 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 39 277 (accept_3_3 8 39 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 39 277 (Polychromatic418967fa.accept_20_7_19_17_1_2794
  7 39 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 39 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 39 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 39 277 (accept_3_3 5 39 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 39
  277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 39 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 39 277 (Polychromatic418967fa.accept_19_3_1_11_1_10454 3 39 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 39 277 (accept_3_3 2 39 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 39 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 1 39 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 39 277))))))))))))))))))))))))))))))))))))))) (allB_succ 38 277
  (allA_of_3_1 38 38 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 37 277 (allA_succ_of_accept 36 37 277
  (Polychromatic418967fa.accept_13_10_11_4_1_2248 36 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 37 277 (accept_3_3 35 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  37 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 34 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 37 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 33 37 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 37 277 (accept_3_3 32 37 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 37 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 31 37 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 37 277
  (Polychromatic418967fa.accept_9_3_1_7_1_97 30 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 37 277 (accept_3_3 29 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  37 277 (Polychromatic418967fa.accept_11_6_4_2_1_599 28 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 37 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 27 37 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 37 277 (accept_3_3 26 37 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 37 277 (Polychromatic418967fa.accept_13_12_11_4_1_3111 25 37 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 37 277
  (Polychromatic418967fa.accept_9_6_1_7_1_577 24 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 37 277 (accept_3_3 23 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  37 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 22 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 37 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 21 37 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 37 277 (accept_3_3 20 37 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 37 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 19 37 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 37 277
  (Polychromatic418967fa.accept_25_18_12_2_1_16971 18 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 37 277 (accept_3_3 17 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 37 277 (Polychromatic418967fa.accept_14_2_9_11_1_3054 16 37 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 37 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 15 37 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 37 277 (accept_3_3 14 37 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 37 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 13
  37 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 37 277
  (Polychromatic418967fa.accept_7_5_2_4_1_126 12 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 37 277 (accept_3_3 11 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  37 277 (Polychromatic418967fa.accept_13_10_11_4_1_2248 10 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 37 277 (Polychromatic418967fa.accept_11_9_4_2_1_600 9 37 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 37 277 (accept_3_3 8 37 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 37 277 (Polychromatic418967fa.accept_13_7_11_4_1_2247 7 37 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 37 277
  (Polychromatic418967fa.accept_7_6_2_4_1_291 6 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 37 277 (accept_3_3 5 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 37
  277 (Polychromatic418967fa.accept_9_4_1_7_1_293 4 37 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 37 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 3 37 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 37 277 (accept_3_3 2 37 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 37 277 (Polychromatic418967fa.accept_19_1_18_11_1_4704 1 37 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 37 277))))))))))))))))))))))))))))))))))))) (allB_succ 36 277
  (allA_succ_of_accept 35 36 277 (accept_3_3 35 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34
  36 277 (Polychromatic418967fa.accept_11_1_3_2_1_1090 34 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 36 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 33 36 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 36 277 (accept_3_3 32 36 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 36 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 31 36 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 36 277
  (Polychromatic418967fa.accept_21_9_15_4_1_2190 30 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 36 277 (accept_3_3 29 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28
  36 277 (Polychromatic418967fa.accept_15_13_6_7_1_1369 28 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 36 277 (Polychromatic418967fa.accept_13_1_10_4_1_954 27 36 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 36 277 (accept_3_3 26 36 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 36 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 25 36 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 36 277
  (Polychromatic418967fa.accept_7_3_1_4_1_121 24 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 36 277 (accept_3_3 23 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  36 277 (Polychromatic418967fa.accept_16_6_4_5_1_2272 22 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 36 277 (Polychromatic418967fa.accept_10_1_6_7_1_710 21 36 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 36 277 (accept_3_3 20 36 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 36 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 19 36 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 36 277
  (Polychromatic418967fa.accept_13_5_10_4_1_1564 18 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 36 277 (accept_3_3 17 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  36 277 (Polychromatic418967fa.accept_15_1_6_7_1_6282 16 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 36 277 (Polychromatic418967fa.accept_16_15_4_5_1_1411 15 36 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 36 277 (accept_3_3 14 36 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 36 277 (Polychromatic418967fa.accept_10_3_6_7_1_2188 13 36 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 36 277
  (Polychromatic418967fa.accept_7_5_1_4_1_122 12 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 36 277 (accept_3_3 11 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  36 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 10 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 36 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 9 36 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 36 277 (accept_3_3 8 36 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 36 277 (Polychromatic418967fa.accept_13_7_10_4_1_919 7 36 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 36 277
  (Polychromatic418967fa.accept_13_6_10_4_1_957 6 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 36 277 (accept_3_3 5 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 36
  277 (Polychromatic418967fa.accept_14_4_8_11_1_794 4 36 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 36 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 3 36 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 36 277 (accept_3_3 2 36 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 36 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 1 36 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 36 277)))))))))))))))))))))))))))))))))))) (allB_succ 35
  277 (allA_of_3_1 35 35 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 34 277 (allA_succ_of_accept 33 34 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 34 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 34 277 (accept_3_3 32 34 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31
  34 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 34 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 34 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 30 34 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 34 277 (accept_3_3 29 34 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 34 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 28 34 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 34 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 34 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 34 277 (accept_3_3 26 34 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  34 277 (Polychromatic418967fa.accept_11_3_1_2_1_1063 25 34 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 34 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 24 34 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 34 277 (accept_3_3 23 34 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 34 277 (Polychromatic418967fa.accept_10_2_4_7_1_352 22 34 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 34 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 34 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 34 277 (accept_3_3 20 34 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  34 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 34 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 34 277 (Polychromatic418967fa.accept_15_3_4_7_1_1352 18 34 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 34 277 (accept_3_3 17 34 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 34 277 (Polychromatic418967fa.accept_7_2_6_4_1_29 16 34 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 34 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 34 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 34 277 (accept_3_3 14 34 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  34 277 (Polychromatic418967fa.accept_10_3_4_7_1_353 13 34 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 34 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 12 34 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 34 277 (accept_3_3 11 34 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 34 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 10 34 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 34 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 34 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 34 277 (accept_3_3 8 34 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 34
  277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 34 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 34 277 (Polychromatic418967fa.accept_19_6_15_11_1_4738 6 34 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 34 277 (accept_3_3 5 34 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 34 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 4 34 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 34 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 34
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 34 277 (accept_3_3 2 34 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 34 277 (Polychromatic418967fa.accept_10_1_4_7_1_374 1
  34 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 34 277))))))))))))))))))))))))))))))))))
  (allB_succ 33 277 (allA_succ_of_accept 32 33 277 (accept_3_3 32 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 33 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 31 33 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 33 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 30 33 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 33 277 (accept_3_3 29 33 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 33 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 28
  33 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 33 277
  (Polychromatic418967fa.accept_7_6_5_4_1_297 27 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 33 277 (accept_3_3 26 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  33 277 (Polychromatic418967fa.accept_10_5_3_7_1_1108 25 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 33 277 (Polychromatic418967fa.accept_10_4_3_7_1_1110 24 33 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 33 277 (accept_3_3 23 33 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 33 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 33 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 33 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 21 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 33 277 (accept_3_3 20 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  33 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 19 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 33 277 (Polychromatic418967fa.accept_17_1_16_5_1_3670 18 33 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 33 277 (accept_3_3 17 33 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 33 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 33 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 33 277
  (Polychromatic418967fa.accept_7_1_5_4_1_134 15 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 33 277 (accept_3_3 14 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  33 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 13 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 33 277 (Polychromatic418967fa.accept_8_4_1_5_1_186 12 33 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 33 277 (accept_3_3 11 33 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 33 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 33 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 33 277
  (Polychromatic418967fa.accept_7_2_5_4_1_115 9 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 33 277 (accept_3_3 8 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 33
  277 (Polychromatic418967fa.accept_19_7_14_11_1_4724 7 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 33 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 6 33 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 33 277 (accept_3_3 5 33 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 33 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 33 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 33 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 3 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 33 277 (accept_3_3 2 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 33
  277 (Polychromatic418967fa.accept_7_1_5_4_1_134 1 33 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 33 277))))))))))))))))))))))))))))))))) (allB_succ 32 277 (allA_of_3_1 32 32 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allB_succ 31 277 (allA_succ_of_accept 30 31 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 31
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 31 277 (accept_3_3 29 31 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 31 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 28
  31 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 31 277
  (Polychromatic418967fa.accept_7_6_3_4_1_294 27 31 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 31 277 (accept_3_3 26 31 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  31 277 (Polychromatic418967fa.accept_13_12_5_4_1_3133 25 31 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 31 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 24 31 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 31 277 (accept_3_3 23 31 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 31 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 31 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 31 277
  (Polychromatic418967fa.accept_9_3_4_7_1_89 21 31 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 31 277 (accept_3_3 20 31 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  31 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 19 31 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 31 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 31 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 31 277 (accept_3_3 17 31 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 31 277 (Polychromatic418967fa.accept_10_6_1_7_1_342 16 31 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 31 277
  (Polychromatic418967fa.accept_7_1_3_4_1_128 15 31 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 31 277 (accept_3_3 14 31 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  31 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 13 31 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 31 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 12 31 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 31 277 (accept_3_3 11 31 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 31 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 31 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 31 277
  (Polychromatic418967fa.accept_13_9_5_4_1_1591 9 31 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 31 277 (accept_3_3 8 31 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 31
  277 (Polychromatic418967fa.accept_11_7_9_2_1_260 7 31 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 31 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 31 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 31 277 (accept_3_3 5 31 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 31 277 (Polychromatic418967fa.accept_10_4_1_7_1_371 4 31 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 31 277 (Polychromatic418967fa.accept_9_3_4_7_1_89 3 31
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 31 277 (accept_3_3 2 31 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 31 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 1
  31 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 31 277)))))))))))))))))))))))))))))))
  (allB_succ 30 277 (allA_succ_of_accept 29 30 277 (accept_3_3 29 30 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 30 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 28 30 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 30 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 30 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 30 277 (accept_3_3 26 30 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 30 277 (Polychromatic418967fa.accept_16_9_14_5_1_2239
  25 30 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 30 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 24 30 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 30 277 (accept_3_3 23 30 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  30 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 22 30 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 30 277 (Polychromatic418967fa.accept_18_3_12_7_1_6728 21 30 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 30 277 (accept_3_3 20 30 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 30 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 30 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 30 277
  (Polychromatic418967fa.accept_20_18_10_17_1_11450 18 30 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 30 277 (accept_3_3 17 30 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 30 277 (Polychromatic418967fa.accept_11_5_8_2_1_588 16 30 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 30 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 30 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 30 277 (accept_3_3 14 30 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 30 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 13
  30 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 30 277
  (Polychromatic418967fa.accept_7_5_2_4_1_126 12 30 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 30 277 (accept_3_3 11 30 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  30 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 10 30 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 30 277 (Polychromatic418967fa.accept_14_9_2_11_1_780 9 30 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 30 277 (accept_3_3 8 30 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 30 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 30 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 30 277
  (Polychromatic418967fa.accept_7_6_2_4_1_291 6 30 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 30 277 (accept_3_3 5 30 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 30
  277 (Polychromatic418967fa.accept_9_4_3_7_1_296 4 30 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 30 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 30 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 30 277 (accept_3_3 2 30 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 30 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 1 30 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 30 277)))))))))))))))))))))))))))))) (allB_succ 29 277 (allA_of_3_1
  29 29 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 28 277 (allA_succ_of_accept 27 28 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 28 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 28 277 (accept_3_3 26 28 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25
  28 277 (Polychromatic418967fa.accept_8_1_4_5_1_48 25 28 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 28 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 24 28 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 28 277 (accept_3_3 23 28 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 28 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 22 28 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 28 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 28 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 28 277 (accept_3_3 20 28 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  28 277 (Polychromatic418967fa.accept_10_9_8_7_1_714 19 28 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 28 277 (Polychromatic418967fa.accept_13_5_2_4_1_3955 18 28 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 28 277 (accept_3_3 17 28 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 28 277 (Polychromatic418967fa.accept_17_16_11_5_1_9843 16 28 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 28 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 28 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 28 277 (accept_3_3 14 28 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  28 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 13 28 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 28 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 12 28 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 28 277 (accept_3_3 11 28 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 28 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 10 28 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 28 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 28 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 28 277 (accept_3_3 8 28 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 28
  277 (Polychromatic418967fa.accept_16_7_12_5_1_734 7 28 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 28 277 (Polychromatic418967fa.accept_9_6_1_7_1_577 6 28 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 28 277 (accept_3_3 5 28 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 28 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 4 28 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 28 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 28 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 28 277 (accept_3_3 2 28 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 28
  277 (Polychromatic418967fa.accept_8_1_4_5_1_48 1 28 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 28 277)))))))))))))))))))))))))))) (allB_succ 27 277 (allA_succ_of_accept 26 27 277 (accept_3_3 26 27 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 27 277
  (Polychromatic418967fa.accept_15_10_12_7_1_1358 25 27 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 27 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 24 27 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 27 277 (accept_3_3 23 27 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 27 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 27 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 27 277 (Polychromatic418967fa.accept_12_9_3_1_1_303
  21 27 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 27 277 (accept_3_3 20
  27 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 27 277
  (Polychromatic418967fa.accept_7_5_6_4_1_117 19 27 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 27 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 27 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 27 277 (accept_3_3 17 27 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 27 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 27 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 27 277
  (Polychromatic418967fa.accept_17_15_10_5_1_1573 15 27 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 27 277 (accept_3_3 14 27 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  27 277 (Polychromatic418967fa.accept_17_13_10_5_1_2566 13 27 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 27 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 12 27 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 27 277 (accept_3_3 11 27 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 27 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 27 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 27 277
  (Polychromatic418967fa.accept_7_2_6_4_1_29 9 27 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 27 277 (accept_3_3 8 27 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 27
  277 (Polychromatic418967fa.accept_16_7_11_5_1_4402 7 27 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 27 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 27 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 27 277 (accept_3_3 5 27 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 27 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 27 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 27 277
  (Polychromatic418967fa.accept_7_3_6_4_1_30 3 27 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 27 277 (accept_3_3 2 27 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 27
  277 (Polychromatic418967fa.accept_19_1_8_11_1_3378 1 27 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 27 277))))))))))))))))))))))))))) (allB_succ 26 277 (allA_of_3_1 26 26 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allB_succ 25 277 (allA_succ_of_accept 24 25 277 (Polychromatic418967fa.accept_13_11_12_4_1_3945
  24 25 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 25 277 (accept_3_3 23
  25 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 25 277
  (Polychromatic418967fa.accept_10_2_5_7_1_1124 22 25 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 25 277 (Polychromatic418967fa.accept_13_8_12_4_1_4858 21 25 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 25 277 (accept_3_3 20 25 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 25 277 (Polychromatic418967fa.accept_15_4_10_7_1_1356 19 25 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 25 277
  (Polychromatic418967fa.accept_10_8_5_7_1_358 18 25 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 25 277 (accept_3_3 17 25 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  25 277 (Polychromatic418967fa.accept_13_3_12_4_1_110 16 25 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 25 277 (Polychromatic418967fa.accept_13_2_12_4_1_943 15 25 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 25 277 (accept_3_3 14 25 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 25 277 (Polychromatic418967fa.accept_10_3_5_7_1_330 13 25 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 25 277
  (Polychromatic418967fa.accept_8_4_1_5_1_186 12 25 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 25 277 (accept_3_3 11 25 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  25 277 (Polychromatic418967fa.accept_20_10_5_17_1_8556 10 25 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 25 277 (Polychromatic418967fa.accept_23_9_2_1_1_16970 9 25 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 25 277 (accept_3_3 8 25 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 25 277 (Polychromatic418967fa.accept_13_7_12_4_1_450 7 25 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 25 277
  (Polychromatic418967fa.accept_23_6_2_1_1_16969 6 25 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 25 277 (accept_3_3 5 25 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 25
  277 (Polychromatic418967fa.accept_8_4_1_5_1_186 4 25 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 25 277 (Polychromatic418967fa.accept_10_3_5_7_1_330 3 25 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 25 277 (accept_3_3 2 25 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 25 277 (Polychromatic418967fa.accept_11_1_3_2_1_1090 1 25 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 25 277))))))))))))))))))))))))) (allB_succ 24 277
  (allA_succ_of_accept 23 24 277 (accept_3_3 23 24 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22
  24 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 22 24 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 24 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 21 24 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 24 277 (accept_3_3 20 24 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 24 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 19 24 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 24 277
  (Polychromatic418967fa.accept_21_18_3_4_1_5013 18 24 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 24 277 (accept_3_3 17 24 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16
  24 277 (Polychromatic418967fa.accept_15_1_9_7_1_3130 16 24 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 24 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 15 24 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 24 277 (accept_3_3 14 24 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 24 277 (Polychromatic418967fa.accept_7_6_3_4_1_294 13 24 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 24 277
  (Polychromatic418967fa.accept_9_3_6_7_1_562 12 24 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 24 277 (accept_3_3 11 24 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  24 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 10 24 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 24 277 (Polychromatic418967fa.accept_17_9_7_5_1_1566 9 24 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 24 277 (accept_3_3 8 24 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 24 277 (Polychromatic418967fa.accept_13_7_11_4_1_2247 7 24 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 24 277
  (Polychromatic418967fa.accept_7_6_3_4_1_294 6 24 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 24 277 (accept_3_3 5 24 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 24
  277 (Polychromatic418967fa.accept_9_4_6_7_1_286 4 24 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 24 277 (Polychromatic418967fa.accept_9_3_6_7_1_562 3 24 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 24 277 (accept_3_3 2 24 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 24 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 1 24 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 24 277)))))))))))))))))))))))) (allB_succ 23 277 (allA_of_3_1 23 23
  277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 22 277 (allA_succ_of_accept 21 22 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 22 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 22 277 (accept_3_3 20 22 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19
  22 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 22 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 22 277 (Polychromatic418967fa.accept_13_5_9_4_1_441 18 22 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 22 277 (accept_3_3 17 22 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 22 277 (Polychromatic418967fa.accept_12_4_10_1_1_706 16 22 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 22 277
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 22 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 22 277 (accept_3_3 14 22 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  22 277 (Polychromatic418967fa.accept_18_13_4_7_1_4086 13 22 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 22 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 12 22 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 22 277 (accept_3_3 11 22 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 22 277 (Polychromatic418967fa.accept_7_3_1_4_1_121 10 22 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 22 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 22 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 22 277 (accept_3_3 8 22 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 22
  277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 22 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 22 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 6 22 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 22 277 (accept_3_3 5 22 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 22 277 (Polychromatic418967fa.accept_10_4_2_7_1_373 4 22 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 22 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 22
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 22 277 (accept_3_3 2 22 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 22 277 (Polychromatic418967fa.accept_9_1_4_7_1_7 1 22
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 22 277)))))))))))))))))))))) (allB_succ 21
  277 (allA_succ_of_accept 20 21 277 (accept_3_3 20 21 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 21 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 19 21 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 21 277 (Polychromatic418967fa.accept_14_4_7_11_1_790 18 21 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 21 277 (accept_3_3 17 21 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 21 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 21 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 21 277
  (Polychromatic418967fa.accept_9_6_3_7_1_580 15 21 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 21 277 (accept_3_3 14 21 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  21 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 13 21 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 21 277 (Polychromatic418967fa.accept_11_1_10_2_1_58 12 21 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 21 277 (accept_3_3 11 21 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 21 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 21 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 21 277
  (Polychromatic418967fa.accept_13_9_8_4_1_937 9 21 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 21 277 (accept_3_3 8 21 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 21
  277 (Polychromatic418967fa.accept_22_7_21_13_1_5994 7 21 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 21 277 (Polychromatic418967fa.accept_9_6_3_7_1_580 6 21 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 21 277 (accept_3_3 5 21 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 21 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 21 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 21 277
  (Polychromatic418967fa.accept_12_3_9_1_1_290 3 21 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 21 277 (accept_3_3 2 21 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 21
  277 (Polychromatic418967fa.accept_9_1_3_7_1_6 1 21 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 21 277))))))))))))))))))))) (allB_succ 20 277 (allA_of_3_1 20 20 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allB_succ 19 277 (allA_succ_of_accept 18 19 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 19 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 19 277 (accept_3_3 17 19 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 19 277 (Polychromatic418967fa.accept_7_2_5_4_1_115 16
  19 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 19 277
  (Polychromatic418967fa.accept_7_1_5_4_1_134 15 19 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 19 277 (accept_3_3 14 19 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  19 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 13 19 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 19 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 12 19 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 19 277 (accept_3_3 11 19 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 19 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 19 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 19 277
  (Polychromatic418967fa.accept_7_2_5_4_1_115 9 19 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 19 277 (accept_3_3 8 19 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 19
  277 (Polychromatic418967fa.accept_13_7_6_4_1_933 7 19 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 19 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 19 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 19 277 (accept_3_3 5 19 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 19 277 (Polychromatic418967fa.accept_9_4_1_7_1_293 4 19 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 19 277 (Polychromatic418967fa.accept_9_3_1_7_1_97 3 19
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 19 277 (accept_3_3 2 19 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 19 277 (Polychromatic418967fa.accept_7_1_5_4_1_134 1
  19 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 19 277))))))))))))))))))) (allB_succ 18
  277 (allA_succ_of_accept 17 18 277 (accept_3_3 17 18 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 18 277 (Polychromatic418967fa.accept_17_16_1_5_1_2600 16 18 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 18 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 18 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 18 277 (accept_3_3 14 18 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 18 277 (Polychromatic418967fa.accept_16_13_2_5_1_3336 13 18 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 18 277
  (Polychromatic418967fa.accept_13_12_5_4_1_3133 12 18 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 18 277 (accept_3_3 11 18 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10
  18 277 (Polychromatic418967fa.accept_13_10_5_4_1_3107 10 18 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 18 277 (Polychromatic418967fa.accept_10_9_8_7_1_714 9 18 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 18 277 (accept_3_3 8 18 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 18 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 18 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 18 277
  (Polychromatic418967fa.accept_13_6_5_4_1_3924 6 18 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 18 277 (accept_3_3 5 18 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 18
  277 (Polychromatic418967fa.accept_15_4_3_7_1_713 4 18 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 18 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 18 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 18 277 (accept_3_3 2 18 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 18 277 (Polychromatic418967fa.accept_13_1_5_4_1_463 1 18 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 18 277)))))))))))))))))) (allB_succ 17 277 (allA_of_3_1 17 17 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 16 277 (allA_succ_of_accept 15 16 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 16 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 16 277 (accept_3_3 14 16 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  16 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 13 16 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 16 277 (Polychromatic418967fa.accept_7_5_2_4_1_126 12 16 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 16 277 (accept_3_3 11 16 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 16 277 (Polychromatic418967fa.accept_12_10_4_1_1_1843 10 16 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 16 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 16 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 16 277 (accept_3_3 8 16 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 16
  277 (Polychromatic418967fa.accept_13_7_3_4_1_459 7 16 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 16 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 6 16 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 16 277 (accept_3_3 5 16 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 16 277 (Polychromatic418967fa.accept_17_4_16_5_1_8635 4 16 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 16 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 3 16
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 16 277 (accept_3_3 2 16 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 16 277 (Polychromatic418967fa.accept_10_1_6_7_1_710 1
  16 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 16 277)))))))))))))))) (allB_succ 15 277
  (allA_succ_of_accept 14 15 277 (accept_3_3 14 15 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13
  15 277 (Polychromatic418967fa.accept_9_4_6_7_1_286 13 15 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 15 277 (Polychromatic418967fa.accept_7_5_1_4_1_122 12 15 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 15 277 (accept_3_3 11 15 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 15 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 15 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 15 277
  (Polychromatic418967fa.accept_11_9_4_2_1_600 9 15 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 15 277 (accept_3_3 8 15 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 15
  277 (Polychromatic418967fa.accept_17_7_15_5_1_3649 7 15 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 15 277 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 15 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 15 277 (accept_3_3 5 15 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 15 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 15 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 15 277
  (Polychromatic418967fa.accept_7_3_1_4_1_121 3 15 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 15 277 (accept_3_3 2 15 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 15
  277 (Polychromatic418967fa.accept_9_1_6_7_1_285 1 15 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 15 277))))))))))))))) (allB_succ 14 277 (allA_of_3_1 14 14 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ 13 277 (allA_succ_of_accept 12 13 277 (Polychromatic418967fa.accept_7_5_6_4_1_117 12 13 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 13 277 (accept_3_3 11 13 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 13 277 (Polychromatic418967fa.accept_7_3_6_4_1_30 10 13 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 13 277
  (Polychromatic418967fa.accept_7_2_6_4_1_29 9 13 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 13 277 (accept_3_3 8 13 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 13
  277 (Polychromatic418967fa.accept_19_7_13_11_1_1208 7 13 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 13 277 (Polychromatic418967fa.accept_9_6_4_7_1_300 6 13 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 13 277 (accept_3_3 5 13 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 13 277 (Polychromatic418967fa.accept_10_4_3_7_1_1110 4 13 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 13 277
  (Polychromatic418967fa.accept_7_3_6_4_1_30 3 13 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 13 277 (accept_3_3 2 13 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 13
  277 (Polychromatic418967fa.accept_9_1_4_7_1_7 1 13 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 13 277))))))))))))) (allB_succ 12 277 (allA_succ_of_accept 11 12 277 (accept_3_3 11 12 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 12 277 (Polychromatic418967fa.accept_9_1_3_7_1_6 10 12 277
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 12 277
  (Polychromatic418967fa.accept_7_2_5_4_1_115 9 12 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 12 277 (accept_3_3 8 12 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 12
  277 (Polychromatic418967fa.accept_13_7_12_4_1_450 7 12 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 12 277 (Polychromatic418967fa.accept_7_6_5_4_1_297 6 12 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 12 277 (accept_3_3 5 12 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 12 277 (Polychromatic418967fa.accept_9_4_3_7_1_296 4 12 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 12 277
  (Polychromatic418967fa.accept_11_3_1_2_1_1063 3 12 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 12 277 (accept_3_3 2 12 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 12
  277 (Polychromatic418967fa.accept_7_1_5_4_1_134 1 12 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 12 277)))))))))))) (allB_succ 11 277 (allA_of_3_1 11 11 277 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ 10 277 (allA_succ_of_accept 9 10 277 (Polychromatic418967fa.accept_6_3_4_1_1_8 9 10 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 10 277 (accept_3_3 8 10 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 10 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 10 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 10 277
  (Polychromatic418967fa.accept_7_6_3_4_1_294 6 10 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 10 277 (accept_3_3 5 10 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 10
  277 (Polychromatic418967fa.accept_9_4_1_7_1_293 4 10 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 10 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 10 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 10 277 (accept_3_3 2 10 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 10 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 1 10 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 10 277)))))))))) (allB_succ 9 277 (allA_succ_of_accept 8 9 277
  (accept_3_3 8 9 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 9 277
  (Polychromatic418967fa.accept_11_7_9_2_1_260 7 9 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 9 277 (Polychromatic418967fa.accept_7_6_2_4_1_291 6 9 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 9 277 (accept_3_3 5 9 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 9 277 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 9 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 9 277 (Polychromatic418967fa.accept_12_3_9_1_1_290 3 9
  277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 9 277 (accept_3_3 2 9 277
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 9 277 (Polychromatic418967fa.accept_15_1_9_7_1_3130 1
  9 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 9 277))))))))) (allB_succ 8 277
  (allA_of_3_1 8 8 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 7 277 (allA_succ_of_accept 6 7 277
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 7 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 7 277 (accept_3_3 5 7 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 7 277
  (Polychromatic418967fa.accept_14_4_7_11_1_790 4 7 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 7 277 (Polychromatic418967fa.accept_13_3_7_4_1_435 3 7 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 7 277 (accept_3_3 2 7 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 7 277 (Polychromatic418967fa.accept_21_1_7_4_1_4947 1 7 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 7 277))))))) (allB_succ 6 277 (allA_succ_of_accept 5 6 277
  (accept_3_3 5 6 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 6 277
  (Polychromatic418967fa.accept_9_4_6_7_1_286 4 6 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 6 277 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 6 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 6 277 (accept_3_3 2 6 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 6 277 (Polychromatic418967fa.accept_9_1_6_7_1_285 1 6 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 6 277)))))) (allB_succ 5 277 (allA_of_3_1 5 5 277 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allB_succ 4 277 (allA_succ_of_accept 3 4 277
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 4 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 4 277 (accept_3_3 2 4 277 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 4 277
  (Polychromatic418967fa.accept_8_1_4_5_1_48 1 4 277 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 4 277)))) (allB_succ 3 277 (allA_succ_of_accept 2 3 277 (accept_3_3 2 3 277 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 3 277 (Polychromatic418967fa.accept_7_1_3_4_1_128 1 3 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 3 277))) (allB_succ 2 277 (allA_of_3_1 2 2 277 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allB_two
  277)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


