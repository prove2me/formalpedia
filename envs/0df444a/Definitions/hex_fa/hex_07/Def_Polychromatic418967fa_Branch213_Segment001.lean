-- Prove2me | Definitions.hex_fa.hex_07.Def_Polychromatic418967fa_Branch213_Segment001
-- name    : Polychromatic418967fa_Branch213_Segment001
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:35:39.75383+00:00
-- url     : https://prove2.me/theorems/fa0775f8-dc70-474c-847a-86467c28a59b
-- title:
--   Polychromatic branch proof segment
-- statement:
--   Checked segment of the pinned Polychromatic branch proof. Kernel types, definition values and allowed axioms match the original proof.
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/FourThree/Compute.lean

import Definitions.hex_c1.hex_a3.Def_Polychromatic418967fa_Helpers016
import Definitions.hex_84.hex_94.Def_Polychromatic418967fa_Branch213_Segment000
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.defProp false

def Polychromatic418967fa.branch_213_segment_001 : allB 157 213 :=
  allB_succ' 58 156 213 (Eq.refl Bool.true) (allA_succ_of_gcd 57 156 213 3 19 52 71 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 156 213
  (Polychromatic418967fa.accept_9_2_3_6_1_88 56 156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 156 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 55 156 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 156 213 3 18 52 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 156 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 53
  156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 156 213
  (Polychromatic418967fa.accept_9_7_3_6_1_270 52 156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 156 213 3 17 52 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 156 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 50 156 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 156 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 49
  156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 156 213 3 16 52 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 156 213
  (Polychromatic418967fa.accept_7_5_2_3_1_106 47 156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 156 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 46 156 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 156 213 3 15 52 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 156 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 44
  156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 156 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 43 156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 156 213 3 14 52 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 156 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 41 156 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 156 213 (Polychromatic418967fa.accept_7_5_2_3_1_106
  40 156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 156 213 3 13 52 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 156 213
  (Polychromatic418967fa.accept_9_2_3_6_1_88 38 156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 156 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 37 156 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 156 213 3 12 52 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 156 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 35
  156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 156 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 34 156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 156 213 3 11 52 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 156 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 32 156 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 156 213 (Polychromatic418967fa.accept_9_4_3_6_1_532
  31 156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 156 213 3 10 52 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 156 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 29 156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 156 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 28 156 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 156 213 3 9 52 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 156 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 26
  156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 156 213
  (Polychromatic418967fa.accept_8_1_4_5_1_48 25 156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 156 213 3 8 52 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 156 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 23 156 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 156 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 22 156 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 156 213 3 7 52 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 156 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 20 156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 156 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 19 156 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 156 213 3 6 52 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 156 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 17
  156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 156 213
  (Polychromatic418967fa.accept_9_7_3_6_1_270 16 156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 156 213 3 5 52 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 156 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 14 156 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 156 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 13 156 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 156 213 3 4 52 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 156 213
  (Polychromatic418967fa.accept_9_2_3_6_1_88 11 156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 156 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 10 156 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 156 213 3 3 52 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 156 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 8 156 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 156 213
  (Polychromatic418967fa.accept_9_7_3_6_1_270 7 156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 156 213 3 2 52 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 156 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 5 156 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 156 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 4 156 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 156 213 3 1 52 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 156 213
  (Polychromatic418967fa.accept_9_2_3_6_1_88 2 156 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 156 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 1 156 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 156 213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 59 155 213 (Eq.refl Bool.true) (allA_succ_of_accept 58 155 213 (accept_3_4 58 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 155 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 57 155 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 155 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 56 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 155 213 (accept_3_4 55 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 155 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 155 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 53 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 155 213 (accept_3_4 52 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 155 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 51 155 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 155 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 155 213 (accept_3_4 49 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 155 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 48 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 155 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 47 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 155 213 (accept_3_4 46 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 155 213 (Polychromatic418967fa.accept_13_6_12_5_1_2304 45 155 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 155 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 155 213 (accept_3_4 43 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 155 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 155 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 41 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 155 213 (accept_3_4 40 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 155 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 39 155 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 155 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 155 213 (accept_3_4 37 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 155 213 (Polychromatic418967fa.accept_15_6_5_3_1_1988 36 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 155 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 35 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 155 213 (accept_3_4 34 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 155 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 33 155 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 155 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 155 213 (accept_3_4 31 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 155 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 155 213 (Polychromatic418967fa.accept_27_2_20_24_1_12607 29 155 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 155 213 (accept_3_4 28 155 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 155 213 (Polychromatic418967fa.accept_10_7_5_3_1_542 27 155
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 155 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 155 213 (accept_3_4 25 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 155 213 (Polychromatic418967fa.accept_15_9_5_3_1_554 24 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 155 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 23 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 155 213 (accept_3_4 22 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 155 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 21 155 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 155 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 155 213 (accept_3_4 19 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 155 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 155 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 17 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 155 213 (accept_3_4 16 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 155 213 (Polychromatic418967fa.accept_12_3_11_9_1_193 15 155 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 155 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 155 213 (accept_3_4 13 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 155 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 12 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 155 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 11 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 155 213 (accept_3_4 10 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 155 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 9 155 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 155 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 155 213 (accept_3_4 7 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  155 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 155 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 5 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 155 213 (accept_3_4 4 155 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 155 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 3 155 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 155 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 155 213 (accept_3_4 1 155 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 155
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 60 154 213 (Eq.refl Bool.true)
  (allA_succ_of_accept 59 154 213 (accept_3_5 59 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 154 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 58 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 154 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 57 154 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 154 213 (accept_3_5 56 154 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 154 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 154 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 154 213
  (Polychromatic418967fa.accept_12_6_10_9_1_531 54 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 154 213 (accept_3_5 53 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 154 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 52 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 154 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 154 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 154 213 (accept_3_5 50 154 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 154 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 154 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 154 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 48 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 154 213 (accept_3_5 47 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 154 213 (Polychromatic418967fa.accept_13_7_11_5_1_2302 46 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 154 213 (Polychromatic418967fa.accept_13_6_11_5_1_133 45 154 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 154 213 (accept_3_5 44 154 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 154 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 154 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 154 213
  (Polychromatic418967fa.accept_12_6_10_9_1_531 42 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 154 213 (accept_3_5 41 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 154 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 40 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 154 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 154 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 154 213 (accept_3_5 38 154 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 154 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 154 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 154 213
  (Polychromatic418967fa.accept_19_17_2_4_1_4278 36 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 154 213 (accept_3_5 35 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 154 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 34 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 154 213 (Polychromatic418967fa.accept_13_7_11_5_1_2302 33 154 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 154 213 (accept_3_5 32 154 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 154 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 154 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 154 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 30 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 154 213 (accept_3_5 29 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 154 213 (Polychromatic418967fa.accept_16_12_10_5_1_5457 28 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 154 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 154 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 154 213 (accept_3_5 26 154 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 154 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 154 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 154 213
  (Polychromatic418967fa.accept_18_6_10_15_1_9963 24 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 154 213 (accept_3_5 23 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 154 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 22 154 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 154 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 21 154 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 154 213 (accept_3_5 20 154 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 154 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 19
  154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 154 213
  (Polychromatic418967fa.accept_12_6_10_9_1_531 18 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 154 213 (accept_3_5 17 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 154 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 16 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 154 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 154 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 154 213 (accept_3_5 14 154 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 154 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 154 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 154 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 12 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 154 213 (accept_3_5 11 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 154 213 (Polychromatic418967fa.accept_17_10_1_9_1_11372 10 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 154 213 (Polychromatic418967fa.accept_10_9_4_3_1_539 9 154 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 154 213 (accept_3_5 8 154 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 154 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 154 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 154 213
  (Polychromatic418967fa.accept_12_6_10_9_1_531 6 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 154 213 (accept_3_5 5 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  154 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 4 154 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 154 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 154 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 154 213 (accept_3_5 2 154 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 154 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 154 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 154
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 61 153 213 (Eq.refl Bool.true)
  (allA_succ_of_gcd 60 153 213 3 20 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 153 213 (Polychromatic418967fa.accept_16_11_9_5_1_4412 59 153 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 153 213
  (Polychromatic418967fa.accept_7_2_6_3_1_100 58 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 153 213 3 19 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 153 213 (Polychromatic418967fa.accept_13_4_10_5_1_1644 56 153 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 153 213
  (Polychromatic418967fa.accept_19_17_1_4_1_7022 55 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 153 213 3 18 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 153 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 53 153 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 153 213 (Polychromatic418967fa.accept_8_4_1_5_1_186
  52 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 153 213 3 17 51 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 153 213
  (Polychromatic418967fa.accept_19_12_1_4_1_8471 50 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 153 213 (Polychromatic418967fa.accept_11_5_10_4_1_1157 49 153 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 153 213 3 16 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 153 213 (Polychromatic418967fa.accept_13_8_10_5_1_977
  47 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 153 213
  (Polychromatic418967fa.accept_7_4_6_3_1_271 46 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 153 213 3 15 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 153 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 44 153 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 153 213
  (Polychromatic418967fa.accept_13_4_10_5_1_1644 43 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 153 213 3 14 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 153 213 (Polychromatic418967fa.accept_13_2_10_5_1_1643 41 153 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 153 213
  (Polychromatic418967fa.accept_18_4_9_15_1_3383 40 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 153 213 3 13 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 153 213 (Polychromatic418967fa.accept_11_5_10_4_1_1157 38 153 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 153 213
  (Polychromatic418967fa.accept_7_2_6_3_1_100 37 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 153 213 3 12 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 153 213 (Polychromatic418967fa.accept_18_17_9_15_1_7268 35 153 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 153 213
  (Polychromatic418967fa.accept_13_8_10_5_1_977 34 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 153 213 3 11 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 153 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 32 153 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 153 213
  (Polychromatic418967fa.accept_19_12_1_4_1_8471 31 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 153 213 3 10 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 153 213 (Polychromatic418967fa.accept_16_13_9_5_1_3302 29 153 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 153 213
  (Polychromatic418967fa.accept_8_4_1_5_1_186 28 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 153 213 3 9 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 153 213 (Polychromatic418967fa.accept_19_7_1_4_1_12606 26 153 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 153 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 25 153 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 153 213 3 8 51 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 153 213
  (Polychromatic418967fa.accept_7_2_6_3_1_100 23 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 153 213 (Polychromatic418967fa.accept_18_4_9_15_1_3383 22 153 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 153 213 3 7 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 153 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 20
  153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 153 213
  (Polychromatic418967fa.accept_13_6_10_5_1_1648 19 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 153 213 3 6 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 153 213 (Polychromatic418967fa.accept_13_4_10_5_1_1644 17 153 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 153 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 16 153 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 153 213 3 5 51 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 153 213
  (Polychromatic418967fa.accept_16_14_9_5_1_4388 14 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 153 213 (Polychromatic418967fa.accept_16_13_9_5_1_3302 13 153 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 153 213 3 4 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 153 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 11
  153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 153 213
  (Polychromatic418967fa.accept_14_10_13_3_1_2552 10 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 9 153 213 3 3 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 8 153 213 (Polychromatic418967fa.accept_13_8_10_5_1_977 8 153 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 153 213 (Polychromatic418967fa.accept_19_7_1_4_1_12606
  7 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 153 213 3 2 51 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 153 213
  (Polychromatic418967fa.accept_11_5_10_4_1_1157 5 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 153 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 4 153 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 153 213 3 1 51 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 153 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 2 153 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 153 213
  (Polychromatic418967fa.accept_16_1_9_5_1_5443 1 153 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 153 213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 62 152 213 (Eq.refl
  Bool.true) (allA_succ_of_accept 61 152 213 (accept_3_4 61 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 152 213 (Polychromatic418967fa.accept_16_12_8_5_1_3316 60 152 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 152 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 152 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 152 213 (accept_3_4 58 152 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 152 213 (Polychromatic418967fa.accept_7_1_5_3_1_268
  57 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 152 213
  (Polychromatic418967fa.accept_9_2_8_6_1_79 56 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 152 213 (accept_3_4 55 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 152 213 (Polychromatic418967fa.accept_12_6_8_9_1_553 54 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 152 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 152 213 (accept_3_4 52 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 152 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 51 152 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 152 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 50 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 152 213 (accept_3_4 49 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 152 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 48 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 152 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 152 213 (accept_3_4 46 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 152 213 (Polychromatic418967fa.accept_10_5_2_3_1_239 45 152 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 152 213
  (Polychromatic418967fa.accept_7_2_5_3_1_98 44 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 152 213 (accept_3_4 43 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 152 213 (Polychromatic418967fa.accept_12_6_8_9_1_553 42 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 152 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 152 213 (accept_3_4 40 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 152 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 39 152 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 152 213
  (Polychromatic418967fa.accept_9_2_8_6_1_79 38 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 152 213 (accept_3_4 37 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 152 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 36 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 152 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 152 213 (accept_3_4 34 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 152 213 (Polychromatic418967fa.accept_14_5_12_3_1_3397 33 152 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 152 213
  (Polychromatic418967fa.accept_9_5_8_6_1_281 32 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 152 213 (accept_3_4 31 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 152 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 30 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 152 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 152 213 (accept_3_4 28 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 152 213 (Polychromatic418967fa.accept_13_1_9_5_1_1598 27 152 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 152 213
  (Polychromatic418967fa.accept_22_4_20_15_1_7892 26 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 152 213 (accept_3_4 25 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 152 213 (Polychromatic418967fa.accept_11_2_9_4_1_310 24 152 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 152 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 152 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 152 213 (accept_3_4 22 152 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 152 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 21
  152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 152 213
  (Polychromatic418967fa.accept_9_2_8_6_1_79 20 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 152 213 (accept_3_4 19 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 152 213 (Polychromatic418967fa.accept_12_6_8_9_1_553 18 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 152 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 152 213 (accept_3_4 16 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 152 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 15 152 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 152 213
  (Polychromatic418967fa.accept_9_5_8_6_1_281 14 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 152 213 (accept_3_4 13 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 152 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 12 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 152 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 152 213 (accept_3_4 10 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 152 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 9 152 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 152 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 8 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 152 213 (accept_3_4 7 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  152 213 (Polychromatic418967fa.accept_12_6_8_9_1_553 6 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 152 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 152 213 (accept_3_4 4 152 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 152 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 3 152 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 152 213
  (Polychromatic418967fa.accept_7_2_5_3_1_98 2 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 152 213 (accept_3_4 1 152 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 152
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 63 151 213 (Eq.refl Bool.true)
  (allA_succ_of_accept 62 151 213 (accept_3_5 62 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 151 213 (Polychromatic418967fa.accept_24_13_7_21_1_7257 61 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 151 213 (Polychromatic418967fa.accept_16_12_7_5_1_1412 60 151 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 151 213 (accept_3_5 59 151 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 151 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 151 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 151 213
  (Polychromatic418967fa.accept_7_1_4_3_1_21 57 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 151 213 (accept_3_5 56 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 151 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 55 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 151 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 151 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 151 213 (accept_3_5 53 151 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 151 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 151 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 151 213
  (Polychromatic418967fa.accept_11_7_8_4_1_718 51 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 151 213 (accept_3_5 50 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 151 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 49 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 151 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 48 151 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 151 213 (accept_3_5 47 151 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 151 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 151 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 151 213
  (Polychromatic418967fa.accept_11_1_8_4_1_717 45 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 151 213 (accept_3_5 44 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 151 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 43 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 151 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 151 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 151 213 (accept_3_5 41 151 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 151 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 151 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 151 213
  (Polychromatic418967fa.accept_9_3_7_6_1_76 39 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 151 213 (accept_3_5 38 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 151 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 37 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 151 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 36 151 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 151 213 (accept_3_5 35 151 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 151 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 151 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 151 213
  (Polychromatic418967fa.accept_19_14_18_4_1_4275 33 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 151 213 (accept_3_5 32 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 151 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 31 151 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 151 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 151 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 151 213 (accept_3_5 29 151 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 151 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 28
  151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 151 213
  (Polychromatic418967fa.accept_7_6_4_3_1_266 27 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 151 213 (accept_3_5 26 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 151 213 (Polychromatic418967fa.accept_13_12_8_5_1_976 25 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 151 213 (Polychromatic418967fa.accept_17_7_15_9_1_9019 24 151 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 151 213 (accept_3_5 23 151 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 151 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 151 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 151 213
  (Polychromatic418967fa.accept_9_3_7_6_1_76 21 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 151 213 (accept_3_5 20 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 151 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 19 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 151 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 151 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 151 213 (accept_3_5 17 151 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 151 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 151 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 151 213
  (Polychromatic418967fa.accept_7_1_4_3_1_21 15 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 151 213 (accept_3_5 14 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 151 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 13 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 151 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 12 151 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 151 213 (accept_3_5 11 151 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 151 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 151 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 151 213
  (Polychromatic418967fa.accept_25_9_1_13_1_12605 9 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 151 213 (accept_3_5 8 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  151 213 (Polychromatic418967fa.accept_11_7_8_4_1_718 7 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 151 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 151 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 151 213 (accept_3_5 5 151 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 151 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 151 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 151 213
  (Polychromatic418967fa.accept_9_3_7_6_1_76 3 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 151 213 (accept_3_5 2 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  151 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 1 151 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 151 213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 64 150 213
  (Eq.refl Bool.true) (allA_succ_of_gcd 63 150 213 3 21 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 150 213 (Polychromatic418967fa.accept_12_2_6_9_1_19 62 150 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 150 213
  (Polychromatic418967fa.accept_20_1_10_13_1_12604 61 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 60 150 213 3 20 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 59 150 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 150 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 150 213
  (Polychromatic418967fa.accept_11_3_7_4_1_1133 58 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 150 213 3 19 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 150 213 (Polychromatic418967fa.accept_12_8_6_9_1_1608 56 150 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 150 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 55 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 150 213 3 18 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 150 213 (Polychromatic418967fa.accept_18_17_6_15_1_8704 53 150 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 150 213
  (Polychromatic418967fa.accept_11_8_7_4_1_3011 52 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 150 213 3 17 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 150 213 (Polychromatic418967fa.accept_12_2_6_9_1_19 50 150 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 150 213
  (Polychromatic418967fa.accept_14_7_10_3_1_1034 49 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 150 213 3 16 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 150 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 150 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 150 213 (Polychromatic418967fa.accept_12_10_6_9_1_549
  46 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 150 213 3 15 50 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 150 213
  (Polychromatic418967fa.accept_12_8_6_9_1_1608 44 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 150 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 150 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 150 213 3 14 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 150 213 (Polychromatic418967fa.accept_11_8_7_4_1_3011
  41 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 150 213
  (Polychromatic418967fa.accept_12_4_6_9_1_548 40 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 150 213 3 13 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 150 213 (Polychromatic418967fa.accept_12_2_6_9_1_19 38 150 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 150 213
  (Polychromatic418967fa.accept_13_11_7_5_1_2314 37 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 150 213 3 12 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 150 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 150 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 150 213 (Polychromatic418967fa.accept_12_10_6_9_1_549
  34 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 150 213 3 11 50 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 150 213
  (Polychromatic418967fa.accept_12_8_6_9_1_1608 32 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 150 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 150 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 150 213 3 10 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 150 213
  (Polychromatic418967fa.accept_17_12_14_9_1_5079 29 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 150 213 (Polychromatic418967fa.accept_12_4_6_9_1_548 28 150 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 150 213 3 9 50 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 150 213
  (Polychromatic418967fa.accept_12_2_6_9_1_19 26 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 150 213 (Polychromatic418967fa.accept_11_3_7_4_1_1133 25 150 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 150 213 3 8 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 150 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 23
  150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 150 213
  (Polychromatic418967fa.accept_12_10_6_9_1_549 22 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 150 213 3 7 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 150 213 (Polychromatic418967fa.accept_12_8_6_9_1_1608 20 150 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 150 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 150 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 150 213 3 6 50 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 150 213
  (Polychromatic418967fa.accept_16_1_6_5_1_4385 17 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 150 213 (Polychromatic418967fa.accept_12_4_6_9_1_548 16 150 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 150 213 3 5 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 150 213 (Polychromatic418967fa.accept_11_3_7_4_1_1133
  14 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 150 213
  (Polychromatic418967fa.accept_14_13_10_3_1_1037 13 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 150 213 3 4 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 150 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 150 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 150 213
  (Polychromatic418967fa.accept_12_10_6_9_1_549 10 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 150 213 3 3 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 150 213 (Polychromatic418967fa.accept_11_8_7_4_1_3011 8 150 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 150 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 150 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 150 213 3 2 50 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 150 213
  (Polychromatic418967fa.accept_17_5_14_9_1_5104 5 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 150 213 (Polychromatic418967fa.accept_12_4_6_9_1_548 4 150 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 150 213 3 1 50 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 150 213 (Polychromatic418967fa.accept_12_2_6_9_1_19 2 150 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 150 213
  (Polychromatic418967fa.accept_16_1_6_5_1_4385 1 150 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 150 213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 65 149 213 (Eq.refl
  Bool.true) (allA_succ_of_accept 64 149 213 (accept_3_4 64 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 149 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 63 149 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 149 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 62 149 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 149 213 (accept_3_4 61 149 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 149 213
  (Polychromatic418967fa.accept_18_6_5_15_1_7292 60 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 149 213 (Polychromatic418967fa.accept_19_2_16_4_1_8525 59 149 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 149 213 (accept_3_4 58 149 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 149 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 57 149 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 149 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 56
  149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 149 213 (accept_3_4 55
  149 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 149 213
  (Polychromatic418967fa.accept_7_5_2_3_1_106 54 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 149 213 (Polychromatic418967fa.accept_9_8_5_6_1_538 53 149 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 149 213 (accept_3_4 52 149 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 149 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 51 149 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 149 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 50 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 149 213 (accept_3_4 49 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 149 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 48 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 149 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 47 149 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 149 213 (accept_3_4 46 149 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 149 213 (Polychromatic418967fa.accept_18_9_5_15_1_2246 45 149 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 149 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 149 213 (accept_3_4 43 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 149 213 (Polychromatic418967fa.accept_13_3_6_5_1_2336 42 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 149 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 41 149 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 149 213 (accept_3_4 40 149 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 149 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 39 149 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 149 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 38 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 149 213 (accept_3_4 37 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 149 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 36 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 149 213 (Polychromatic418967fa.accept_9_8_5_6_1_538 35 149 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 149 213 (accept_3_4 34 149 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 149 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 33 149 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 149 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 149 213 (accept_3_4 31 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 149 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 30 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 149 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 29 149 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 149 213 (accept_3_4 28 149 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 149 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 27 149 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 149 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 26 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 149 213 (accept_3_4 25 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 149 213 (Polychromatic418967fa.accept_10_4_9_3_1_1907 24 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 149 213 (Polychromatic418967fa.accept_13_10_6_5_1_2297 23 149 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 149 213 (accept_3_4 22 149 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 149 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 21 149 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 149 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 149 213 (accept_3_4 19 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 149 213 (Polychromatic418967fa.accept_21_18_2_3_1_9685 18 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 149 213 (Polychromatic418967fa.accept_9_8_5_6_1_538 17 149 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 149 213 (accept_3_4 16 149 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 149 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 15 149 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 149 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 14 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 149 213 (accept_3_4 13 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 149 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 12 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 149 213 (Polychromatic418967fa.accept_9_2_5_6_1_536 11 149 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 149 213 (accept_3_4 10 149 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 149 213 (Polychromatic418967fa.accept_18_9_5_15_1_2246 9 149 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 149 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 149 213 (accept_3_4 7 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  149 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 6 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 149 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 5 149 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 149 213 (accept_3_4 4 149 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 149 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 3 149 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 149 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 2 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 149 213 (accept_3_4 1 149 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 149
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 66 148 213 (Eq.refl Bool.true)
  (allA_succ_of_accept 65 148 213 (accept_3_5 65 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 148 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 64 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 148 213 (Polychromatic418967fa.accept_16_15_4_5_1_1411 63 148 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 148 213 (accept_3_5 62 148 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 148 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 148 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 148 213
  (Polychromatic418967fa.accept_7_4_1_3_1_277 60 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 148 213 (accept_3_5 59 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 148 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 58 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 148 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 57 148 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 148 213 (accept_3_5 56 148 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 148 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 148 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 148 213
  (Polychromatic418967fa.accept_7_5_1_3_1_103 54 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 148 213 (accept_3_5 53 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 148 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 52 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 148 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 51 148 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 148 213 (accept_3_5 50 148 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 148 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 148 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 148 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 48 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 148 213 (accept_3_5 47 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 148 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 46 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 148 213 (Polychromatic418967fa.accept_10_5_8_3_1_229 45 148 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 148 213 (accept_3_5 44 148 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 148 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 148 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 148 213
  (Polychromatic418967fa.accept_12_6_4_9_1_544 42 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 148 213 (accept_3_5 41 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 148 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 40 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 148 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 39 148 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 148 213 (accept_3_5 38 148 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 148 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 148 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 148 213
  (Polychromatic418967fa.accept_10_6_8_3_1_930 36 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 148 213 (accept_3_5 35 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 148 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 34 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 148 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 33 148 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 148 213 (accept_3_5 32 148 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 148 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 148 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 148 213
  (Polychromatic418967fa.accept_7_2_1_3_1_102 30 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 148 213 (accept_3_5 29 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 148 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 28 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 148 213 (Polychromatic418967fa.accept_15_12_13_3_1_1915 27 148 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 148 213 (accept_3_5 26 148 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 148 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 148 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 148 213
  (Polychromatic418967fa.accept_15_9_13_3_1_535 24 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 148 213 (accept_3_5 23 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 148 213 (Polychromatic418967fa.accept_16_6_4_5_1_2272 22 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 148 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 21 148 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 148 213 (accept_3_5 20 148 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 148 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 148 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 148 213
  (Polychromatic418967fa.accept_7_4_1_3_1_277 18 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 148 213 (accept_3_5 17 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 148 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 16 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 148 213 (Polychromatic418967fa.accept_10_5_8_3_1_229 15 148 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 148 213 (accept_3_5 14 148 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 148 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 148 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 148 213
  (Polychromatic418967fa.accept_7_5_1_3_1_103 12 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 148 213 (accept_3_5 11 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 148 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 10 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 148 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 9 148 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 148 213 (accept_3_5 8 148 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 148 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 148 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 148 213
  (Polychromatic418967fa.accept_10_6_8_3_1_930 6 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 148 213 (accept_3_5 5 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  148 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 4 148 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 148 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 3 148 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 148 213 (accept_3_5 2 148 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 148 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 148 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 148
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 67 147 213 (Eq.refl Bool.true)
  (allA_succ_of_gcd 66 147 213 3 22 49 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 147 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 65 147 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 147 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 64
  147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 147 213 3 21 49 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 147 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 147 213 (Polychromatic418967fa.accept_9_7_3_6_1_270 61 147 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 147 213 3 20 49 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 147 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 59
  147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 147 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 58 147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 147 213 3 19 49 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 147 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 56 147 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 147 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 55
  147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 147 213 3 18 49 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 147 213
  (Polychromatic418967fa.accept_9_8_3_6_1_533 53 147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 147 213 (Polychromatic418967fa.accept_9_7_3_6_1_270 52 147 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 147 213 3 17 49 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 147 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 50
  147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 147 213
  (Polychromatic418967fa.accept_9_4_3_6_1_532 49 147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 147 213 3 16 49 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 147 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 47 147 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 147 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 46
  147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 147 213 3 15 49 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 147 213
  (Polychromatic418967fa.accept_9_8_3_6_1_533 44 147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 147 213 (Polychromatic418967fa.accept_9_7_3_6_1_270 43 147 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 147 213 3 14 49 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 147 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 41
  147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 147 213
  (Polychromatic418967fa.accept_9_4_3_6_1_532 40 147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 147 213 3 13 49 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 147 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 147 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 147 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 37
  147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 147 213 3 12 49 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 147 213
  (Polychromatic418967fa.accept_9_8_3_6_1_533 35 147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 147 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 147 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 147 213 3 11 49 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 147 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 32
  147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 147 213
  (Polychromatic418967fa.accept_9_4_3_6_1_532 31 147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 147 213 3 10 49 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 147 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 29 147 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 147 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 28
  147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 147 213 3 9 49 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 147 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 147 213 (Polychromatic418967fa.accept_9_7_3_6_1_270 25 147 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 147 213 3 8 49 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 147 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 23
  147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 147 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 22 147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 147 213 3 7 49 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 147 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 20 147 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 147 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 19 147 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 147 213 3 6 49 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 147 213
  (Polychromatic418967fa.accept_9_8_3_6_1_533 17 147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 147 213 (Polychromatic418967fa.accept_9_7_3_6_1_270 16 147 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 147 213 3 5 49 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 147 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 14
  147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 147 213
  (Polychromatic418967fa.accept_9_4_3_6_1_532 13 147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 147 213 3 4 49 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 147 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 11 147 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 147 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 147 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 147 213 3 3 49 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 147 213
  (Polychromatic418967fa.accept_9_8_3_6_1_533 8 147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 147 213 (Polychromatic418967fa.accept_9_7_3_6_1_270 7 147 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 147 213 3 2 49 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 147 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 5 147 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 147 213
  (Polychromatic418967fa.accept_9_4_3_6_1_532 4 147 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 147 213 3 1 49 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 147 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 147 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 147 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 1 147 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 147
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 68 146 213 (Eq.refl Bool.true)
  (allA_succ_of_accept 67 146 213 (accept_3_4 67 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 146 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 66 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 146 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 65 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 146 213 (accept_3_4 64 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 146 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 146 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 146 213
  (Polychromatic418967fa.accept_9_8_2_6_1_875 62 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 146 213 (accept_3_4 61 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 146 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 60 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 146 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 146 213 (accept_3_4 58 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 146 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 57 146 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 146 213
  (Polychromatic418967fa.accept_22_12_14_15_1_9434 56 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 146 213 (accept_3_4 55 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 146 213 (Polychromatic418967fa.accept_12_6_2_9_1_537 54 146 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 146 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 146 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 146 213 (accept_3_4 52 146 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 146 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 51
  146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 146 213
  (Polychromatic418967fa.accept_9_5_2_6_1_265 50 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 146 213 (accept_3_4 49 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 146 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 48 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 146 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 146 213 (accept_3_4 46 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 146 213 (Polychromatic418967fa.accept_13_6_3_5_1_3167 45 146 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 146 213
  (Polychromatic418967fa.accept_7_2_6_3_1_100 44 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 146 213 (accept_3_4 43 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 146 213 (Polychromatic418967fa.accept_12_6_2_9_1_537 42 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 146 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 146 213 (accept_3_4 40 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 146 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 146 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 146 213
  (Polychromatic418967fa.accept_10_8_6_3_1_1394 38 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 146 213 (accept_3_4 37 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 146 213 (Polychromatic418967fa.accept_15_6_11_3_1_1172 36 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 146 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 146 213 (accept_3_4 34 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 146 213 (Polychromatic418967fa.accept_17_16_10_9_1_11361 33 146 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 146 213
  (Polychromatic418967fa.accept_7_4_6_3_1_271 32 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 146 213 (accept_3_4 31 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 146 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 30 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 146 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 146 213 (accept_3_4 28 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 146 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 146 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 146 213
  (Polychromatic418967fa.accept_9_8_2_6_1_875 26 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 146 213 (accept_3_4 25 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 146 213 (Polychromatic418967fa.accept_13_11_3_5_1_982 24 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 146 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 23 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 146 213 (accept_3_4 22 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 146 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 21 146 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 146 213
  (Polychromatic418967fa.accept_17_3_10_9_1_8970 20 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 146 213 (accept_3_4 19 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 146 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 18 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 146 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 146 213 (accept_3_4 16 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 146 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 146 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 146 213
  (Polychromatic418967fa.accept_9_5_2_6_1_265 14 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 146 213 (accept_3_4 13 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 146 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 12 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 146 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 146 213 (accept_3_4 10 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 146 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 9 146 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 146 213
  (Polychromatic418967fa.accept_9_8_2_6_1_875 8 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 146 213 (accept_3_4 7 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  146 213 (Polychromatic418967fa.accept_12_6_2_9_1_537 6 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 146 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 146 213 (accept_3_4 4 146 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 146 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 146 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 146 213
  (Polychromatic418967fa.accept_7_2_6_3_1_100 2 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 146 213 (accept_3_4 1 146 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 146
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 69 145 213 (Eq.refl Bool.true)
  (allA_succ_of_accept 68 145 213 (accept_3_5 68 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 145 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 67 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 145 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 66 145 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 145 213 (accept_3_5 65 145 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 145 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 145 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 145 213
  (Polychromatic418967fa.accept_12_3_1_9_1_202 63 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 145 213 (accept_3_5 62 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 145 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 61 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 145 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 60 145 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 145 213 (accept_3_5 59 145 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 145 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 58 145 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 145 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 57 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 145 213 (accept_3_5 56 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 145 213 (Polychromatic418967fa.accept_13_3_2_5_1_1632 55 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 145 213 (Polychromatic418967fa.accept_14_12_5_3_1_1011 54 145 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 145 213 (accept_3_5 53 145 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 145 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 145 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 145 213
  (Polychromatic418967fa.accept_7_2_5_3_1_98 51 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 145 213 (accept_3_5 50 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 145 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 49 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 145 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 48 145 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 145 213 (accept_3_5 47 145 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 145 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 145 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 145 213
  (Polychromatic418967fa.accept_16_13_1_5_1_5469 45 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 145 213 (accept_3_5 44 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 145 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 43 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 145 213 (Polychromatic418967fa.accept_10_2_5_3_1_1408 42 145 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 145 213 (accept_3_5 41 145 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 145 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 145 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 145 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 39 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 145 213 (accept_3_5 38 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 145 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 37 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 145 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 36 145 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 145 213 (accept_3_5 35 145 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 145 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 145 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 145 213
  (Polychromatic418967fa.accept_13_7_2_5_1_2344 33 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 145 213 (accept_3_5 32 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 145 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 31 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 145 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 30 145 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 145 213 (accept_3_5 29 145 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 145 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 145 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 145 213
  (Polychromatic418967fa.accept_10_7_5_3_1_542 27 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 145 213 (accept_3_5 26 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 145 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 25 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 145 213 (Polychromatic418967fa.accept_15_9_10_3_1_2845 24 145 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 145 213 (accept_3_5 23 145 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 145 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 145 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 145 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 21 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 145 213 (accept_3_5 20 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 145 213 (Polychromatic418967fa.accept_20_19_5_13_1_2593 19 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 145 213 (Polychromatic418967fa.accept_10_8_5_3_1_543 18 145 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 145 213 (accept_3_5 17 145 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 145 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 145 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 145 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 15 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 145 213 (accept_3_5 14 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 145 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 13 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 145 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 12 145 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 145 213 (accept_3_5 11 145 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 145 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 145 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 145 213
  (Polychromatic418967fa.accept_7_2_5_3_1_98 9 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 145 213 (accept_3_5 8 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  145 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 7 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 145 213 (Polychromatic418967fa.accept_11_6_2_4_1_1703 6 145 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 145 213 (accept_3_5 5 145 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 145 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 145 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 145 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 3 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 145 213 (accept_3_5 2 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  145 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 1 145 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 145 213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 70 144
  213 (Eq.refl Bool.true) (allA_succ_of_gcd 69 144 213 3 23 48 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 144 213 (Polychromatic418967fa.accept_13_3_1_5_1_499 68 144 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 144 213
  (Polychromatic418967fa.accept_10_7_4_3_1_560 67 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 144 213 3 22 48 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 144 213 (Polychromatic418967fa.accept_15_5_9_3_1_528 65 144 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 144 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 64
  144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 144 213 3 21 48 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 144 213
  (Polychromatic418967fa.accept_7_6_4_3_1_266 62 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 144 213 (Polychromatic418967fa.accept_13_9_1_5_1_964 61 144 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 144 213 3 20 48 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 144 213 (Polychromatic418967fa.accept_10_9_4_3_1_539
  59 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 144 213
  (Polychromatic418967fa.accept_13_6_1_5_1_3988 58 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 144 213 3 19 48 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 144 213 (Polychromatic418967fa.accept_13_4_1_5_1_1628 56 144 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 144 213
  (Polychromatic418967fa.accept_7_6_4_3_1_266 55 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 144 213 3 18 48 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 144 213 (Polychromatic418967fa.accept_15_8_9_3_1_1194 53 144 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 144 213
  (Polychromatic418967fa.accept_11_8_1_4_1_2318 52 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 144 213 3 17 48 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 144 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 50 144 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 144 213 (Polychromatic418967fa.accept_10_9_4_3_1_539
  49 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 144 213 3 16 48 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 144 213
  (Polychromatic418967fa.accept_10_7_4_3_1_560 47 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 144 213 (Polychromatic418967fa.accept_21_4_18_3_1_11175 46 144 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 144 213 3 15 48 71 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 144 213
  (Polychromatic418967fa.accept_21_2_18_3_1_9697 44 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 144 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 43 144 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 144 213 3 14 48 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 144 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 41
  144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 144 213
  (Polychromatic418967fa.accept_15_10_9_3_1_1947 40 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 144 213 3 13 48 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 144 213 (Polychromatic418967fa.accept_13_12_1_5_1_1650 38 144 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 144 213
  (Polychromatic418967fa.accept_10_7_4_3_1_560 37 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 144 213 3 12 48 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 144 213 (Polychromatic418967fa.accept_13_9_1_5_1_964 35 144 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 144 213 (Polychromatic418967fa.accept_7_6_4_3_1_266
  34 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 144 213 3 11 48 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 144 213
  (Polychromatic418967fa.accept_13_6_1_5_1_3988 32 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 144 213 (Polychromatic418967fa.accept_19_12_11_4_1_1844 31 144 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 144 213 3 10 48 71 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 144 213
  (Polychromatic418967fa.accept_7_1_4_3_1_21 29 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 144 213 (Polychromatic418967fa.accept_15_13_9_3_1_1949 28 144 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 144 213 3 9 48 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 144 213 (Polychromatic418967fa.accept_19_7_11_4_1_1872
  26 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 144 213
  (Polychromatic418967fa.accept_13_12_1_5_1_1650 25 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 144 213 3 8 48 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 144 213 (Polychromatic418967fa.accept_15_8_9_3_1_1194 23 144 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 144 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 22 144 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 144 213 3 7 48 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 144 213
  (Polychromatic418967fa.accept_7_6_4_3_1_266 20 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 144 213 (Polychromatic418967fa.accept_10_9_4_3_1_539 19 144 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 144 213 3 6 48 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 144 213 (Polychromatic418967fa.accept_10_7_4_3_1_560
  17 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 144 213
  (Polychromatic418967fa.accept_13_3_1_5_1_499 16 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 144 213 3 5 48 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 144 213 (Polychromatic418967fa.accept_20_14_4_13_1_11212 14 144 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 144 213 (Polychromatic418967fa.accept_7_6_4_3_1_266
  13 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 144 213 3 4 48 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 144 213
  (Polychromatic418967fa.accept_17_11_8_9_1_8919 11 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 144 213 (Polychromatic418967fa.accept_15_10_9_3_1_1947 10 144 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 144 213 3 3 48 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 144 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 8 144 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 144 213
  (Polychromatic418967fa.accept_10_7_4_3_1_560 7 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 144 213 3 2 48 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 144 213 (Polychromatic418967fa.accept_15_5_9_3_1_528 5 144 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 144 213 (Polychromatic418967fa.accept_13_4_1_5_1_1628 4 144 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 144 213 3 1 48 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 144 213
  (Polychromatic418967fa.accept_19_2_11_4_1_12603 2 144 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 144 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 1 144 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 144
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 71 143 213 (Eq.refl Bool.true)
  (allA_succ_of_accept 70 143 213 (accept_3_4 70 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 143 213 (Polychromatic418967fa.accept_15_9_8_3_1_557 69 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 143 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 143 213 (accept_3_4 67 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 143 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 143 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 143 213
  (Polychromatic418967fa.accept_9_2_8_6_1_79 65 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 143 213 (accept_3_4 64 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 143 213 (Polychromatic418967fa.accept_12_3_11_9_1_193 63 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 143 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 143 213 (accept_3_4 61 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 143 213 (Polychromatic418967fa.accept_18_6_17_15_1_4603 60 143 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 143 213
  (Polychromatic418967fa.accept_9_5_8_6_1_281 59 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 143 213 (accept_3_4 58 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 143 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 57 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 143 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 143 213 (accept_3_4 55 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 143 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 143 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 143 213
  (Polychromatic418967fa.accept_17_2_7_9_1_2796 53 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 143 213 (accept_3_4 52 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 143 213 (Polychromatic418967fa.accept_12_3_11_9_1_193 51 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 143 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 143 213 (accept_3_4 49 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 143 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 48 143 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 143 213
  (Polychromatic418967fa.accept_9_2_8_6_1_79 47 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 143 213 (accept_3_4 46 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 143 213 (Polychromatic418967fa.accept_18_9_17_15_1_2267 45 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 143 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 143 213 (accept_3_4 43 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 143 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 143 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 143 213
  (Polychromatic418967fa.accept_9_5_8_6_1_281 41 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 143 213 (accept_3_4 40 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 143 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 39 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 143 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 143 213 (accept_3_4 37 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 143 213 (Polychromatic418967fa.accept_16_4_15_5_1_5537 36 143 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 143 213
  (Polychromatic418967fa.accept_15_5_8_3_1_556 35 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 143 213 (accept_3_4 34 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 143 213 (Polychromatic418967fa.accept_16_1_15_5_1_708 33 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 143 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 143 213 (accept_3_4 31 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 143 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 143 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 143 213
  (Polychromatic418967fa.accept_9_2_8_6_1_79 29 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 143 213 (accept_3_4 28 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 143 213 (Polychromatic418967fa.accept_12_3_11_9_1_193 27 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 143 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 143 213 (accept_3_4 25 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 143 213 (Polychromatic418967fa.accept_15_9_8_3_1_557 24 143 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 143 213
  (Polychromatic418967fa.accept_9_5_8_6_1_281 23 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 143 213 (accept_3_4 22 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 143 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 21 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 143 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 143 213 (accept_3_4 19 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 143 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 143 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 143 213
  (Polychromatic418967fa.accept_16_1_15_5_1_708 17 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 143 213 (accept_3_4 16 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 143 213 (Polychromatic418967fa.accept_12_3_11_9_1_193 15 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 143 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 14 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 143 213 (accept_3_4 13 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 143 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 12 143 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 143 213
  (Polychromatic418967fa.accept_9_2_8_6_1_79 11 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 143 213 (accept_3_4 10 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  143 213 (Polychromatic418967fa.accept_15_9_8_3_1_557 9 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 143 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 143 213 (accept_3_4 7 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 143 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 143 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 143 213
  (Polychromatic418967fa.accept_9_5_8_6_1_281 5 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 143 213 (accept_3_4 4 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  143 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 3 143 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 143 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 143 213 (accept_3_4 1 143 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 143 213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 72 142 213 (Eq.refl Bool.true) (allA_succ_of_gcd 71 142 213 71 1 2 3 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 70 142 213
  (Polychromatic418967fa.accept_15_10_7_3_1_1939 70 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 69 142 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 69 142 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 142 213 (accept_3_5 68 142 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 142 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 142 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 66
  142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 142 213 (accept_3_5 65
  142 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 142 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 64 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 142 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 142 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 142 213 (accept_3_5 62 142 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 142 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 142 213
  (Polychromatic418967fa.accept_11_5_10_4_1_1157 60 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 142 213 (accept_3_5 59 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 142 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 58 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 142 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 57 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 142 213 (accept_3_5 56 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 142 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 142 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 142 213
  (Polychromatic418967fa.accept_7_5_2_3_1_106 54 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 142 213 (accept_3_5 53 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 142 213 (Polychromatic418967fa.accept_19_14_9_4_1_7029 52 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 142 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 142 213 (accept_3_5 50 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 142 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 142 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 142 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 48 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 142 213 (accept_3_5 47 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 142 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 46 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 142 213 (Polychromatic418967fa.accept_10_5_2_3_1_239 45 142 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 142 213 (accept_3_5 44 142 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 142 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 142 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 142 213
  (Polychromatic418967fa.accept_12_6_10_9_1_531 42 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 142 213 (accept_3_5 41 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 142 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 40 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 142 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 142 213 (accept_3_5 38 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 142 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 142 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 142 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 36 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 142 213 (accept_3_5 35 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 142 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 34 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 142 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 33 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 142 213 (accept_3_5 32 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 142 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 142 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 142 213
  (Polychromatic418967fa.accept_9_3_7_6_1_76 30 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 142 213 (accept_3_5 29 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 142 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 28 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 142 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 142 213 (accept_3_5 26 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 142 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 142 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 142 213
  (Polychromatic418967fa.accept_18_6_16_15_1_7287 24 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 142 213 (accept_3_5 23 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 142 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 22 142 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 142 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 21 142 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 142 213 (accept_3_5 20 142 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 142 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 19
  142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 142 213
  (Polychromatic418967fa.accept_12_6_10_9_1_531 18 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 142 213 (accept_3_5 17 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 142 213 (Polychromatic418967fa.accept_11_5_10_4_1_1157 16 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 142 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 142 213 (accept_3_5 14 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 142 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 142 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 142 213
  (Polychromatic418967fa.accept_7_5_2_3_1_106 12 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 142 213 (accept_3_5 11 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 142 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 10 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 142 213 (Polychromatic418967fa.accept_16_9_14_5_1_2239 9 142 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 142 213 (accept_3_5 8 142 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 142 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 142 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 142 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 6 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 142 213 (accept_3_5 5 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  142 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 4 142 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 142 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 142 213 (accept_3_5 2 142 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 142 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 142 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 142
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 73 141 213 (Eq.refl Bool.true)
  (allA_succ_of_gcd 72 141 213 3 24 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 141 213 (Polychromatic418967fa.accept_13_6_11_5_1_133 71 141 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 141 213
  (Polychromatic418967fa.accept_15_10_6_3_1_1160 70 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 141 213 3 23 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 141 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 68 141 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 141 213 (Polychromatic418967fa.accept_7_4_1_3_1_277
  67 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 141 213 3 22 47 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 141 213
  (Polychromatic418967fa.accept_7_2_1_3_1_102 65 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 141 213 (Polychromatic418967fa.accept_17_13_5_9_1_1762 64 141 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 141 213 3 21 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 141 213 (Polychromatic418967fa.accept_10_2_1_3_1_233
  62 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 141 213
  (Polychromatic418967fa.accept_7_5_1_3_1_103 61 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 141 213 3 20 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 141 213 (Polychromatic418967fa.accept_13_7_11_5_1_2302 59 141 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 141 213
  (Polychromatic418967fa.accept_7_2_1_3_1_102 58 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 141 213 3 19 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 141 213 (Polychromatic418967fa.accept_15_11_6_3_1_1192 56 141 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 141 213
  (Polychromatic418967fa.accept_13_3_11_5_1_2348 55 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 141 213 3 18 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 141 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 53 141 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 141 213 (Polychromatic418967fa.accept_10_2_1_3_1_233
  52 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 141 213 3 17 47 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 141 213
  (Polychromatic418967fa.accept_15_5_6_3_1_525 50 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 141 213 (Polychromatic418967fa.accept_16_1_13_5_1_2280 49 141 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 141 213 3 16 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 141 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 47
  141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 141 213
  (Polychromatic418967fa.accept_7_4_1_3_1_277 46 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 141 213 3 15 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 141 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 44 141 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 141 213 (Polychromatic418967fa.accept_19_5_8_4_1_4289
  43 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 141 213 3 14 47 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 141 213
  (Polychromatic418967fa.accept_15_11_6_3_1_1192 41 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 141 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 40 141 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 141 213 3 13 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 141 213 (Polychromatic418967fa.accept_10_8_1_3_1_1374
  38 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 141 213
  (Polychromatic418967fa.accept_7_2_1_3_1_102 37 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 141 213 3 12 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 141 213 (Polychromatic418967fa.accept_11_2_9_4_1_310 35 141 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 141 213
  (Polychromatic418967fa.accept_16_2_13_5_1_2257 34 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 141 213 3 11 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 141 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 32 141 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 141 213 (Polychromatic418967fa.accept_15_1_6_3_1_2827
  31 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 141 213 3 10 47 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 141 213
  (Polychromatic418967fa.accept_13_3_11_5_1_2348 29 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 141 213 (Polychromatic418967fa.accept_10_8_1_3_1_1374 28 141 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 141 213 3 9 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 141 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 26
  141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 141 213
  (Polychromatic418967fa.accept_7_4_1_3_1_277 25 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 141 213 3 8 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 141 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 23 141 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 141 213 (Polychromatic418967fa.accept_10_2_1_3_1_233 22 141
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 141 213 3 7 47 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 141 213
  (Polychromatic418967fa.accept_13_7_11_5_1_2302 20 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 141 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 19 141 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 141 213 3 6 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 141 213 (Polychromatic418967fa.accept_16_1_13_5_1_2280
  17 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 141 213
  (Polychromatic418967fa.accept_7_2_1_3_1_102 16 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 141 213 3 5 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 141 213 (Polychromatic418967fa.accept_17_14_5_9_1_7766 14 141 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 141 213 (Polychromatic418967fa.accept_11_2_9_4_1_310 13 141
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 141 213 3 4 47 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 141 213
  (Polychromatic418967fa.accept_7_4_1_3_1_277 11 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 141 213 (Polychromatic418967fa.accept_15_10_6_3_1_1160 10 141 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 141 213 3 3 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 141 213 (Polychromatic418967fa.accept_10_8_1_3_1_1374 8 141 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 141 213
  (Polychromatic418967fa.accept_13_7_11_5_1_2302 7 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 141 213 3 2 47 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 141 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 5 141 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 141 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 4 141 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 141 213 3 1 47 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 141 213
  (Polychromatic418967fa.accept_7_2_1_3_1_102 2 141 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 141 213 (Polychromatic418967fa.accept_15_1_6_3_1_2827 1 141 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 141
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 74 140 213 (Eq.refl
  Bool.true) (allA_succ_of_accept 73 140 213 (accept_3_4 73 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 140 213 (Polychromatic418967fa.accept_16_8_12_5_1_200 72 140 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 140 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 140 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 140 213 (accept_3_4 70 140 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 140 213
  (Polychromatic418967fa.accept_13_4_10_5_1_1644 69 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 140 213 (Polychromatic418967fa.accept_15_8_5_3_1_1990 68 140 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 140 213 (accept_3_4 67 140 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 140 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 66 140 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 140 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 65
  140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 140 213 (accept_3_4 64
  140 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 140 213
  (Polychromatic418967fa.accept_17_12_4_9_1_3889 63 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 140 213 (Polychromatic418967fa.accept_9_8_5_6_1_538 62 140 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 140 213 (accept_3_4 61 140 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 140 213 (Polychromatic418967fa.accept_13_8_10_5_1_977 60 140 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 140 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 59 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 140 213 (accept_3_4 58 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 140 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 57 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 140 213 (Polychromatic418967fa.accept_9_2_5_6_1_536 56 140 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 140 213 (accept_3_4 55 140 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 140 213 (Polychromatic418967fa.accept_12_6_8_9_1_553 54 140 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 140 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 53 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 140 213 (accept_3_4 52 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 140 213 (Polychromatic418967fa.accept_11_7_8_4_1_718 51 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 140 213 (Polychromatic418967fa.accept_19_12_7_4_1_9873 50 140 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 140 213 (accept_3_4 49 140 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 140 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 48 140 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 140 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 47 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 140 213 (accept_3_4 46 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 140 213 (Polychromatic418967fa.accept_11_1_8_4_1_717 45 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 140 213 (Polychromatic418967fa.accept_9_8_5_6_1_538 44 140 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 140 213 (accept_3_4 43 140 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 140 213 (Polychromatic418967fa.accept_12_6_8_9_1_553 42 140 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 140 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 41 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 140 213 (accept_3_4 40 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 140 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 39 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 140 213 (Polychromatic418967fa.accept_9_2_5_6_1_536 38 140 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 140 213 (accept_3_4 37 140 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 140 213 (Polychromatic418967fa.accept_15_6_5_3_1_1988 36 140 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 140 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 35 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 140 213 (accept_3_4 34 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 140 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 33 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 140 213 (Polychromatic418967fa.accept_13_6_10_5_1_1648 32 140 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 140 213 (accept_3_4 31 140 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 140 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 30 140 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 140 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 29 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 140 213 (accept_3_4 28 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 140 213 (Polychromatic418967fa.accept_21_6_14_3_1_4932 27 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 140 213 (Polychromatic418967fa.accept_9_8_5_6_1_538 26 140 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 140 213 (accept_3_4 25 140 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 140 213 (Polychromatic418967fa.accept_15_9_5_3_1_554 24 140 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 140 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 23 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 140 213 (accept_3_4 22 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 140 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 21 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 140 213 (Polychromatic418967fa.accept_9_2_5_6_1_536 20 140 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 140 213 (accept_3_4 19 140 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 140 213 (Polychromatic418967fa.accept_11_7_8_4_1_718 18 140 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 140 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 17 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 140 213 (accept_3_4 16 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 140 213 (Polychromatic418967fa.accept_13_2_10_5_1_1643 15 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 140 213 (Polychromatic418967fa.accept_17_14_4_9_1_2792 14 140 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 140 213 (accept_3_4 13 140 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 140 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 12 140 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 140 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 11 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 140 213 (accept_3_4 10 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  140 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 9 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 140 213 (Polychromatic418967fa.accept_9_8_5_6_1_538 8 140 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 140 213 (accept_3_4 7 140 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 140 213 (Polychromatic418967fa.accept_12_6_8_9_1_553 6 140 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 140 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 5 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 140 213 (accept_3_4 4 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  140 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 3 140 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 140 213 (Polychromatic418967fa.accept_9_2_5_6_1_536 2 140 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 140 213 (accept_3_4 1 140 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 140 213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 75 139 213 (Eq.refl Bool.true) (allA_succ_of_accept 74 139 213 (accept_3_5 74 139 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 139 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 73 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 139 213
  (Polychromatic418967fa.accept_7_2_6_3_1_100 72 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 139 213 (accept_3_5 71 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 139 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 139 213 (Polychromatic418967fa.accept_11_3_7_4_1_1133 69 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 139 213 (accept_3_5 68 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 139 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 67 139 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 139 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 66 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 139 213 (accept_3_5 65 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 139 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 139 213 (Polychromatic418967fa.accept_11_8_7_4_1_3011 63 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 139 213 (accept_3_5 62 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 139 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 61 139 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 139 213
  (Polychromatic418967fa.accept_7_4_6_3_1_271 60 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 139 213 (accept_3_5 59 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 139 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 139 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 57 139 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 139 213 (accept_3_5 56 139 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 139 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 55 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 139 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 54 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 139 213 (accept_3_5 53 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 139 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 139 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 51 139 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 139 213 (accept_3_5 50 139 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 139 213 (Polychromatic418967fa.accept_20_9_19_13_1_8338 49 139 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 139 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 48 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 139 213 (accept_3_5 47 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 139 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 139 213 (Polychromatic418967fa.accept_17_11_3_9_1_6387 45 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 139 213 (accept_3_5 44 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 139 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 43 139 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 139 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 42 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 139 213 (accept_3_5 41 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 139 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 139 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 39 139 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 139 213 (accept_3_5 38 139 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 139 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 37 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 139 213
  (Polychromatic418967fa.accept_10_6_9_3_1_935 36 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 139 213 (accept_3_5 35 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 139 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 139 213 (Polychromatic418967fa.accept_21_12_13_3_1_2124 33 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 139 213 (accept_3_5 32 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 139 213 (Polychromatic418967fa.accept_15_1_4_3_1_1928 31 139
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 139 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 30 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 139 213 (accept_3_5 29 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 139 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 139 213 (Polychromatic418967fa.accept_12_3_7_9_1_1009 27 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 139 213 (accept_3_5 26 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 139 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 25 139 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 139 213
  (Polychromatic418967fa.accept_10_4_9_3_1_1907 24 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 139 213 (accept_3_5 23 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 139 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 139 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 21 139 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 139 213 (accept_3_5 20 139 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 139 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 19 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 139 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 139 213 (accept_3_5 17 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 139 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 139 213 (Polychromatic418967fa.accept_12_3_7_9_1_1009 15 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 139 213 (accept_3_5 14 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 139 213 (Polychromatic418967fa.accept_19_13_6_4_1_4207 13 139
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 139 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 12 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 139 213 (accept_3_5 11 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 139 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 139 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 9 139 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 139 213 (accept_3_5 8 139 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 139 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 7 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 139 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 139 213 (accept_3_5 5 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  139 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 139 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 139 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 3 139 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 139 213 (accept_3_5 2 139 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 139 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 1 139 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 139
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 76 138 213 (Eq.refl
  Bool.true) (allA_succ_of_gcd 75 138 213 3 25 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 74 138 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 74 138 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 138 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 73 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 138 213 3 24 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 138 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 138 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 138 213 (Polychromatic418967fa.accept_9_7_3_6_1_270
  70 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 138 213 3 23 46 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 138 213
  (Polychromatic418967fa.accept_9_5_3_6_1_269 68 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 138 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 138 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 138 213 3 22 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 138 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 65
  138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 138 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 64 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 138 213 3 21 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 138 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 62 138 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 138 213 (Polychromatic418967fa.accept_9_7_3_6_1_270
  61 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 138 213 3 20 46 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 138 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 138 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 58 138 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 138 213 3 19 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 138 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 56
  138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 138 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 55 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 138 213 3 18 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 138 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 53 138 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 138 213 (Polychromatic418967fa.accept_9_7_3_6_1_270
  52 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 138 213 3 17 46 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 138 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 50 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 138 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 49 138 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 138 213 3 16 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 138 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 47
  138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 138 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 46 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 138 213 3 15 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 138 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 44 138 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 138 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 43
  138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 138 213 3 14 46 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 138 213
  (Polychromatic418967fa.accept_9_5_3_6_1_269 41 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 138 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 40 138 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 138 213 3 13 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 138 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 38
  138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 138 213
  (Polychromatic418967fa.accept_7_2_5_3_1_98 37 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 138 213 3 12 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 138 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 138 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 138 213 (Polychromatic418967fa.accept_9_7_3_6_1_270
  34 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 138 213 3 11 46 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 138 213
  (Polychromatic418967fa.accept_9_5_3_6_1_269 32 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 138 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 138 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 138 213 3 10 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 138 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 29
  138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 138 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 28 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 138 213 3 9 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 138 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 26 138 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 138 213 (Polychromatic418967fa.accept_9_7_3_6_1_270 25 138 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 138 213 3 8 46 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 138 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 138 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 22 138 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 138 213 3 7 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 138 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 20
  138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 138 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 19 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 138 213 3 6 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 138 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 17 138 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 138 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 16 138 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 138 213 3 5 46 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 138 213
  (Polychromatic418967fa.accept_9_5_3_6_1_269 14 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 138 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 13 138 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 138 213 3 4 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 138 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 11
  138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 138 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 10 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 138 213 3 3 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 138 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 8 138 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 138 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 138 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 138 213 3 2 46 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 138 213
  (Polychromatic418967fa.accept_9_5_3_6_1_269 5 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 138 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 4 138 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 138 213 3 1 46 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 138 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 2 138 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 138 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 1 138 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 138 213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 77 137 213
  (Eq.refl Bool.true) (allA_succ_of_accept 76 137 213 (accept_3_4 76 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 137 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 75 137 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 137 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 74 137 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 137 213 (accept_3_4 73 137 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 137 213
  (Polychromatic418967fa.accept_15_12_2_3_1_1146 72 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 137 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 71 137 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 137 213 (accept_3_4 70 137 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 137 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 69 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 137 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 68
  137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 137 213 (accept_3_4 67
  137 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 137 213
  (Polychromatic418967fa.accept_9_3_2_6_1_264 66 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 137 213 (Polychromatic418967fa.accept_10_5_7_3_1_561 65 137 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 137 213 (accept_3_4 64 137 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 137 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 63 137 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 137 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 62 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 137 213 (accept_3_4 61 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 137 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 60 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 137 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 59 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 137 213 (accept_3_4 58 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 137 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 57 137 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 137 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 56 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 137 213 (accept_3_4 55 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 137 213 (Polychromatic418967fa.accept_10_4_7_3_1_54 54 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 137 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 53 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 137 213 (accept_3_4 52 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 137 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 51 137 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 137 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 50 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 137 213 (accept_3_4 49 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 137 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 48 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 137 213 (Polychromatic418967fa.accept_22_3_5_15_1_7860 47 137 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 137 213 (accept_3_4 46 137 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 137 213 (Polychromatic418967fa.accept_10_5_7_3_1_561 45 137
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 137 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 137 213 (accept_3_4 43 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 137 213 (Polychromatic418967fa.accept_15_12_2_3_1_1146 42 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 137 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 41 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 137 213 (accept_3_4 40 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 137 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 39 137 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 137 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 38 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 137 213 (accept_3_4 37 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 137 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 36 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 137 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 35 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 137 213 (accept_3_4 34 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 137 213 (Polychromatic418967fa.accept_16_1_9_5_1_5443 33 137 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 137 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 137 213 (accept_3_4 31 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 137 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 30 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 137 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 29 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 137 213 (accept_3_4 28 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 137 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 27 137 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 137 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 26 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 137 213 (accept_3_4 25 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 137 213 (Polychromatic418967fa.accept_10_4_7_3_1_54 24 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 137 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 23 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 137 213 (accept_3_4 22 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 137 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 21 137 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 137 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 137 213 (accept_3_4 19 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 137 213 (Polychromatic418967fa.accept_21_18_11_3_1_8042 18 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 137 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 17 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 137 213 (accept_3_4 16 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 137 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 15 137 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 137 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 14 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 137 213 (accept_3_4 13 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 137 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 12 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 137 213 (Polychromatic418967fa.accept_13_11_7_5_1_2314 11 137 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 137 213 (accept_3_4 10 137 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 137 213 (Polychromatic418967fa.accept_18_9_11_15_1_4616 9 137
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 137 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 137 213 (accept_3_4 7 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  137 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 6 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 137 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 5 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 137 213 (accept_3_4 4 137 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 137 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 3 137 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 137 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 2 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 137 213 (accept_3_4 1 137 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 137
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 78 136 213 (Eq.refl
  Bool.true) (allA_succ_of_accept 77 136 213 (accept_3_5 77 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 136 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 76 136 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 136 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 75 136 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 136 213 (accept_3_5 74 136 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 136 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 73
  136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 136 213
  (Polychromatic418967fa.accept_21_9_10_3_1_262 72 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 136 213 (accept_3_5 71 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 136 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 70 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 136 213 (Polychromatic418967fa.accept_10_9_6_3_1_545 69 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 136 213 (accept_3_5 68 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 136 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 136 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 136 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 66 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 136 213 (accept_3_5 65 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 136 213 (Polychromatic418967fa.accept_13_12_6_5_1_2335 64 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 136 213 (Polychromatic418967fa.accept_13_11_6_5_1_2339 63 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 136 213 (accept_3_5 62 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 136 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 136 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 136 213
  (Polychromatic418967fa.accept_16_12_8_5_1_3316 60 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 136 213 (accept_3_5 59 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 136 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 58 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 136 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 57 136 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 136 213 (accept_3_5 56 136 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 136 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 136 213
  (Polychromatic418967fa.accept_12_6_4_9_1_544 54 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 136 213 (accept_3_5 53 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 136 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 52 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 136 213 (Polychromatic418967fa.accept_13_12_6_5_1_2335 51 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 136 213 (accept_3_5 50 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 136 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 136 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 136 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 48 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 136 213 (accept_3_5 47 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 136 213 (Polychromatic418967fa.accept_19_8_3_4_1_9865 46 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 136 213 (Polychromatic418967fa.accept_16_13_8_5_1_3298 45 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 136 213 (accept_3_5 44 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 136 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 136 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 136 213
  (Polychromatic418967fa.accept_12_6_4_9_1_544 42 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 136 213 (accept_3_5 41 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 136 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 40 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 136 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 39 136 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 136 213 (accept_3_5 38 136 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 136 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 136 213
  (Polychromatic418967fa.accept_13_10_6_5_1_2297 36 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 136 213 (accept_3_5 35 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 136 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 34 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 136 213 (Polychromatic418967fa.accept_21_12_10_3_1_11112 33 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 136 213 (accept_3_5 32 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 136 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 136 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 136 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 30 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 136 213 (accept_3_5 29 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 136 213 (Polychromatic418967fa.accept_10_8_6_3_1_1394 28 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 136 213 (Polychromatic418967fa.accept_10_7_6_3_1_927 27 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 136 213 (accept_3_5 26 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 136 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 136 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 136 213
  (Polychromatic418967fa.accept_13_11_6_5_1_2339 24 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 136 213 (accept_3_5 23 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 136 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 22 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 136 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 21 136 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 136 213 (accept_3_5 20 136 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 136 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 136 213
  (Polychromatic418967fa.accept_10_8_6_3_1_1394 18 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 136 213 (accept_3_5 17 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 136 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 16 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 136 213 (Polychromatic418967fa.accept_21_15_10_3_1_9578 15 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 136 213 (accept_3_5 14 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 136 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 136 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 136 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 12 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 136 213 (accept_3_5 11 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 136 213 (Polychromatic418967fa.accept_13_10_6_5_1_2297 10 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 136 213 (Polychromatic418967fa.accept_10_9_6_3_1_545 9 136 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 136 213 (accept_3_5 8 136 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 136 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 136 213
  (Polychromatic418967fa.accept_12_6_4_9_1_544 6 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 136 213 (accept_3_5 5 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  136 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 4 136 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 136 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 3 136 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 136 213 (accept_3_5 2 136 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 136 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 136 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 136
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 79 135 213 (Eq.refl
  Bool.true) (allA_succ_of_gcd 78 135 213 3 26 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 77 135 213 (Polychromatic418967fa.accept_10_7_5_3_1_542 77 135 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 135 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 76 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 135 213 3 25 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 135 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 74 135 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 135 213 (Polychromatic418967fa.accept_11_7_3_4_1_729
  73 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 135 213 3 24 45 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 135 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 71 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 135 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 135 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 135 213 3 23 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 135 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 68
  135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 135 213
  (Polychromatic418967fa.accept_10_7_5_3_1_542 67 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 135 213 3 22 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 135 213 (Polychromatic418967fa.accept_12_5_3_9_1_541 65 135 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 135 213 (Polychromatic418967fa.accept_7_1_2_3_1_257
  64 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 135 213 3 21 45 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 135 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 135 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 61 135 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 135 213 3 20 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 135 213 (Polychromatic418967fa.accept_12_11_3_9_1_1630
  59 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 135 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 58 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 135 213 3 19 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 135 213 (Polychromatic418967fa.accept_19_18_2_4_1_7039 56 135 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 135 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 55 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 135 213 3 18 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 135 213 (Polychromatic418967fa.accept_12_5_3_9_1_541 53 135 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 135 213 (Polychromatic418967fa.accept_10_2_5_3_1_1408
  52 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 135 213 3 17 45 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 135 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 135 213 (Polychromatic418967fa.accept_12_1_3_9_1_174 49 135 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 135 213 3 16 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 135 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 47
  135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 135 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 46 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 135 213 3 15 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 135 213 (Polychromatic418967fa.accept_16_12_7_5_1_1412 44 135 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 135 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 43 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 135 213 3 14 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 135 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 41 135 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 135 213 (Polychromatic418967fa.accept_7_5_2_3_1_106
  40 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 135 213 3 13 45 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 135 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 135 213 (Polychromatic418967fa.accept_10_7_5_3_1_542 37 135 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 135 213 3 12 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 135 213 (Polychromatic418967fa.accept_12_11_3_9_1_1630
  35 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 135 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 34 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 135 213 3 11 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 135 213 (Polychromatic418967fa.accept_10_2_5_3_1_1408 32 135 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 135 213
  (Polychromatic418967fa.accept_12_7_3_9_1_999 31 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 135 213 3 10 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 135 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 29 135 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 135 213 (Polychromatic418967fa.accept_10_8_5_3_1_543
  28 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 135 213 3 9 45 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 135 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 135 213 (Polychromatic418967fa.accept_12_1_3_9_1_174 25 135 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 135 213 3 8 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 135 213 (Polychromatic418967fa.accept_12_11_3_9_1_1630
  23 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 135 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 22 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 135 213 3 7 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 135 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 20 135 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 135 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 19 135 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 135 213 3 6 45 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 135 213
  (Polychromatic418967fa.accept_10_7_5_3_1_542 17 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 135 213 (Polychromatic418967fa.accept_18_16_9_15_1_4614 16 135 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 135 213 3 5 45 71 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 135 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 135 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 13 135 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 135 213 3 4 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 135 213 (Polychromatic418967fa.accept_12_11_3_9_1_1630
  11 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 135 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 10 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 135 213 3 3 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 135 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 8 135 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 135 213 (Polychromatic418967fa.accept_10_7_5_3_1_542 7 135 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 135 213 3 2 45 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 135 213
  (Polychromatic418967fa.accept_7_5_2_3_1_106 5 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 135 213 (Polychromatic418967fa.accept_18_4_9_15_1_3383 4 135 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 135 213 3 1 45 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 135 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 135 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 135 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 1 135 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 135 213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 80 134
  213 (Eq.refl Bool.true) (allA_succ_of_accept 79 134 213 (accept_3_4 79 134 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 134 213 (Polychromatic418967fa.accept_12_6_2_9_1_537 78 134 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 134 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 77 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 134 213 (accept_3_4 76 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 134 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 134 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 74 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 134 213 (accept_3_4 73 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 134 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 72 134 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 134 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 71 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 134 213 (accept_3_4 70 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 134 213 (Polychromatic418967fa.accept_10_9_4_3_1_539 69 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 134 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 68 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 134 213 (accept_3_4 67 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 134 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 66 134 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 134 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 65 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 134 213 (accept_3_4 64 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 134 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 134 213 (Polychromatic418967fa.accept_13_10_4_5_1_2331 62 134 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 134 213 (accept_3_4 61 134 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 134 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 60 134 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 134 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 134 213 (accept_3_4 58 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 134 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 57 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 134 213 (Polychromatic418967fa.accept_9_2_8_6_1_79 56 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 134 213 (accept_3_4 55 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 134 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 54 134 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 134 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 53 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 134 213 (accept_3_4 52 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 134 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 134 213 (Polychromatic418967fa.accept_9_5_8_6_1_281 50 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 134 213 (accept_3_4 49 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 134 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 48 134 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 134 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 134 213 (accept_3_4 46 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 134 213 (Polychromatic418967fa.accept_13_6_4_5_1_2330 45 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 134 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 44 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 134 213 (accept_3_4 43 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 134 213 (Polychromatic418967fa.accept_11_9_2_4_1_707 42 134 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 134 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 41 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 134 213 (accept_3_4 40 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 134 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 134 213 (Polychromatic418967fa.accept_9_2_8_6_1_79 38 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 134 213 (accept_3_4 37 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 134 213 (Polychromatic418967fa.accept_13_10_4_5_1_2331 36 134 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 134 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 134 213 (accept_3_4 34 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 134 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 33 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 134 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 32 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 134 213 (accept_3_4 31 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 134 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 30 134 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 134 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 29 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 134 213 (accept_3_4 28 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 134 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 134 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 26 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 134 213 (accept_3_4 25 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 134 213 (Polychromatic418967fa.accept_17_7_15_9_1_9019 24 134 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 134 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 134 213 (accept_3_4 22 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 134 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 21 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 134 213 (Polychromatic418967fa.accept_9_2_8_6_1_79 20 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 134 213 (accept_3_4 19 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 134 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 18 134 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 134 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 17 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 134 213 (accept_3_4 16 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 134 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 134 213 (Polychromatic418967fa.accept_9_5_8_6_1_281 14 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 134 213 (accept_3_4 13 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 134 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 12 134 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 134 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 11 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 134 213 (accept_3_4 10 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  134 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 9 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 134 213 (Polychromatic418967fa.accept_20_8_14_13_1_8213 8 134 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 134 213 (accept_3_4 7 134 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 134 213 (Polychromatic418967fa.accept_11_6_2_4_1_1703 6 134 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 134 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 5 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 134 213 (accept_3_4 4 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  134 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 134 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 134 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 2 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 134 213 (accept_3_4 1 134 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 134 213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 81 133 213 (Eq.refl Bool.true) (allA_succ_of_accept 80 133 213 (accept_3_5 80 133 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 133 213 (Polychromatic418967fa.accept_13_1_3_5_1_140 79 133 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 133 213
  (Polychromatic418967fa.accept_21_15_7_3_1_4886 78 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 133 213 (accept_3_5 77 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 133 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 133 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 75 133 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 133 213 (accept_3_5 74 133 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 133 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 73 133 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 133 213
  (Polychromatic418967fa.accept_15_12_13_3_1_1915 72 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 133 213 (accept_3_5 71 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 133 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 70 133 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 133 213 (Polychromatic418967fa.accept_15_9_13_3_1_535 69 133
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 133 213 (accept_3_5 68 133
  213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 133 213
  (Polychromatic418967fa.accept_9_4_7_6_1_255 67 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 133 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 66 133 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 133 213 (accept_3_5 65 133 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 133 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 133 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 133 213 (Polychromatic418967fa.accept_11_8_1_4_1_2318
  63 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 133 213 (accept_3_5 62
  133 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 133 213
  (Polychromatic418967fa.accept_13_9_3_5_1_1605 61 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 133 213 (Polychromatic418967fa.accept_13_8_3_5_1_1636 60 133 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 133 213 (accept_3_5 59 133 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 133 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 58 133 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 133 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 57
  133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 133 213 (accept_3_5 56
  133 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 133 213
  (Polychromatic418967fa.accept_9_1_7_6_1_75 55 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 133 213 (Polychromatic418967fa.accept_13_2_3_5_1_2294 54 133 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 133 213 (accept_3_5 53 133 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 133 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 133 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 133 213 (Polychromatic418967fa.accept_12_3_1_9_1_202
  51 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 133 213 (accept_3_5 50
  133 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 133 213
  (Polychromatic418967fa.accept_9_4_7_6_1_255 49 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 133 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 48 133 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 133 213 (accept_3_5 47 133 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 133 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 133 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 133 213 (Polychromatic418967fa.accept_13_6_3_5_1_3167
  45 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 133 213 (accept_3_5 44
  133 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 133 213
  (Polychromatic418967fa.accept_21_1_7_3_1_6450 43 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 133 213 (Polychromatic418967fa.accept_15_12_13_3_1_1915 42 133 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 133 213 (accept_3_5 41 133 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 133 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 133 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 133 213
  (Polychromatic418967fa.accept_9_3_7_6_1_76 39 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 133 213 (accept_3_5 38 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 133 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 37 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 133 213 (Polychromatic418967fa.accept_21_15_7_3_1_4886 36 133 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 133 213 (accept_3_5 35 133 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 133 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 133 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 133 213
  (Polychromatic418967fa.accept_21_12_7_3_1_4927 33 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 133 213 (accept_3_5 32 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 133 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 31 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 133 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 30 133 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 133 213 (accept_3_5 29 133 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 133 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 133 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 133 213
  (Polychromatic418967fa.accept_12_3_1_9_1_202 27 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 133 213 (accept_3_5 26 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 133 213 (Polychromatic418967fa.accept_14_11_7_3_1_3416 25 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 133 213 (Polychromatic418967fa.accept_13_11_3_5_1_982 24 133 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 133 213 (accept_3_5 23 133 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 133 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 133 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 133 213
  (Polychromatic418967fa.accept_9_3_7_6_1_76 21 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 133 213 (accept_3_5 20 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 133 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 19 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 133 213 (Polychromatic418967fa.accept_14_4_7_3_1_1718 18 133 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 133 213 (accept_3_5 17 133 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 133 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 133 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 133 213
  (Polychromatic418967fa.accept_12_3_1_9_1_202 15 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 133 213 (accept_3_5 14 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 133 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 13 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 133 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 12 133 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 133 213 (accept_3_5 11 133 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 133 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 133 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 133 213
  (Polychromatic418967fa.accept_13_9_3_5_1_1605 9 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 133 213 (accept_3_5 8 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  133 213 (Polychromatic418967fa.accept_24_7_13_21_1_10971 7 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 133 213 (Polychromatic418967fa.accept_13_6_3_5_1_3167 6 133 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 133 213 (accept_3_5 5 133 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 133 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 133 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 133 213
  (Polychromatic418967fa.accept_9_3_7_6_1_76 3 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 133 213 (accept_3_5 2 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  133 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 1 133 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 133 213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 82 132 213 (Eq.refl Bool.true) (allA_succ_of_gcd 81 132 213 3 27 44 71 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 132 213
  (Polychromatic418967fa.accept_14_10_6_3_1_1055 80 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 132 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 79 132 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 132 213 3 26 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 132 213 (Polychromatic418967fa.accept_13_12_2_5_1_1634
  77 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 132 213
  (Polychromatic418967fa.accept_16_12_4_5_1_2273 76 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 132 213 3 25 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 132 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 74 132 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 132 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 73
  132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 132 213 3 24 44 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 132 213
  (Polychromatic418967fa.accept_10_1_2_3_1_1910 71 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 132 213 (Polychromatic418967fa.accept_16_6_4_5_1_2272 70 132 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 132 213 3 23 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 132 213 (Polychromatic418967fa.accept_13_3_2_5_1_1632
  68 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 132 213
  (Polychromatic418967fa.accept_7_4_6_3_1_271 67 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 132 213 3 22 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 132 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 65 132 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 132 213
  (Polychromatic418967fa.accept_13_12_2_5_1_1634 64 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 132 213 3 21 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 132 213 (Polychromatic418967fa.accept_13_10_2_5_1_1633 62 132 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 132 213
  (Polychromatic418967fa.accept_10_1_2_3_1_1910 61 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 132 213 3 20 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 132 213 (Polychromatic418967fa.accept_13_7_2_5_1_2344 59 132 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 132 213
  (Polychromatic418967fa.accept_7_2_6_3_1_100 58 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 132 213 3 19 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 132 213 (Polychromatic418967fa.accept_13_4_2_5_1_4045 56 132 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 132 213
  (Polychromatic418967fa.accept_10_5_2_3_1_239 55 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 132 213 3 18 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 132 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 53 132 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 132 213
  (Polychromatic418967fa.accept_14_10_6_3_1_1055 52 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 132 213 3 17 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 132 213 (Polychromatic418967fa.accept_17_16_13_9_1_11391 50 132 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 132 213
  (Polychromatic418967fa.accept_8_1_4_5_1_48 49 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 132 213 3 16 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 132 213 (Polychromatic418967fa.accept_15_2_12_3_1_1183 47 132 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 132 213
  (Polychromatic418967fa.accept_7_4_6_3_1_271 46 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 132 213 3 15 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 132 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 44 132 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 132 213 (Polychromatic418967fa.accept_13_4_2_5_1_4045
  43 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 132 213 3 14 44 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 132 213
  (Polychromatic418967fa.accept_8_1_4_5_1_48 41 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 132 213 (Polychromatic418967fa.accept_16_8_4_5_1_4379 40 132 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 132 213 3 13 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 132 213 (Polychromatic418967fa.accept_13_12_2_5_1_1634
  38 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 132 213
  (Polychromatic418967fa.accept_7_2_6_3_1_100 37 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 132 213 3 12 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 132 213 (Polychromatic418967fa.accept_10_5_2_3_1_239 35 132 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 132 213
  (Polychromatic418967fa.accept_18_16_6_15_1_3376 34 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 33 132 213 3 11 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 32 132 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 32 132 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 132 213
  (Polychromatic418967fa.accept_10_1_2_3_1_1910 31 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 132 213 3 10 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 132 213 (Polychromatic418967fa.accept_13_3_2_5_1_1632 29 132 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 132 213
  (Polychromatic418967fa.accept_15_13_12_3_1_1180 28 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 27 132 213 3 9 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 26 132 213 (Polychromatic418967fa.accept_21_5_6_3_1_12580 26 132 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 132 213
  (Polychromatic418967fa.accept_7_4_6_3_1_271 25 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 132 213 3 8 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 132 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 23 132 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 132 213 (Polychromatic418967fa.accept_13_9_2_5_1_2310 22 132
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 132 213 3 7 44 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 132 213
  (Polychromatic418967fa.accept_13_7_2_5_1_2344 20 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 132 213 (Polychromatic418967fa.accept_20_19_12_13_1_2602 19 132 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 132 213 3 6 44 71 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 132 213
  (Polychromatic418967fa.accept_8_1_4_5_1_48 17 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 132 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 16 132 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 132 213 3 5 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 132 213
  (Polychromatic418967fa.accept_19_14_18_4_1_4275 14 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 132 213 (Polychromatic418967fa.accept_15_13_12_3_1_1180 13 132 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 132 213 3 4 44 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 132 213
  (Polychromatic418967fa.accept_7_4_6_3_1_271 11 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 132 213 (Polychromatic418967fa.accept_13_10_2_5_1_1633 10 132 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 132 213 3 3 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 132 213 (Polychromatic418967fa.accept_15_8_12_3_1_1912 8 132 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 132 213
  (Polychromatic418967fa.accept_13_7_2_5_1_2344 7 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 132 213 3 2 44 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 132 213 (Polychromatic418967fa.accept_10_5_2_3_1_239 5 132 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 132 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 4 132 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 132 213 3 1 44 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 132 213
  (Polychromatic418967fa.accept_7_2_6_3_1_100 2 132 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 132 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 1 132 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 132
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 83 131 213 (Eq.refl
  Bool.true) (allA_succ_of_accept 82 131 213 (accept_3_4 82 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 81 131 213 (Polychromatic418967fa.accept_13_3_1_5_1_499 81 131 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 131 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 80 131 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 131 213 (accept_3_4 79 131 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 131 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 78
  131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 131 213
  (Polychromatic418967fa.accept_13_12_1_5_1_1650 77 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 131 213 (accept_3_4 76 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 131 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 75 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 131 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 74 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 131 213 (accept_3_4 73 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 131 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 72 131 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 131 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 71 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 131 213 (accept_3_4 70 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 131 213 (Polychromatic418967fa.accept_13_4_1_5_1_1628 69 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 131 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 131 213 (accept_3_4 67 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 131 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 131 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 131 213
  (Polychromatic418967fa.accept_7_2_5_3_1_98 65 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 131 213 (accept_3_4 64 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 131 213 (Polychromatic418967fa.accept_12_3_11_9_1_193 63 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 131 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 131 213 (accept_3_4 61 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 131 213 (Polychromatic418967fa.accept_11_5_10_4_1_1157 60 131 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 131 213
  (Polychromatic418967fa.accept_15_14_11_3_1_1957 59 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 131 213 (accept_3_4 58 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 131 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 57 131 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 131 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 131 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 131 213 (accept_3_4 55 131 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 131 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 54
  131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 131 213
  (Polychromatic418967fa.accept_9_8_5_6_1_538 53 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 131 213 (accept_3_4 52 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 131 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 51 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 131 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 131 213 (accept_3_4 49 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 131 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 48 131 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 131 213
  (Polychromatic418967fa.accept_9_2_5_6_1_536 47 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 131 213 (accept_3_4 46 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 131 213 (Polychromatic418967fa.accept_13_6_1_5_1_3988 45 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 131 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 131 213 (accept_3_4 43 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 131 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 131 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 131 213
  (Polychromatic418967fa.accept_38_3_17_23_1_12602 41 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 131 213 (accept_3_4 40 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 131 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 39 131 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 131 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 131 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 131 213 (accept_3_4 37 131 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 131 213 (Polychromatic418967fa.accept_7_1_5_3_1_268
  36 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 131 213
  (Polychromatic418967fa.accept_9_8_5_6_1_538 35 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 131 213 (accept_3_4 34 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 131 213 (Polychromatic418967fa.accept_22_11_21_15_1_7853 33 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 32 131 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 131 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 131 213 (accept_3_4 31 131 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 131 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 131 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 131 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 29 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 131 213 (accept_3_4 28 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 131 213 (Polychromatic418967fa.accept_11_5_10_4_1_1157 27 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 131 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 131 213 (accept_3_4 25 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 131 213 (Polychromatic418967fa.accept_16_8_3_5_1_5512 24 131 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 131 213
  (Polychromatic418967fa.accept_7_2_5_3_1_98 23 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 131 213 (accept_3_4 22 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 131 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 21 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 131 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 131 213 (accept_3_4 19 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 131 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 131 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 131 213
  (Polychromatic418967fa.accept_9_8_5_6_1_538 17 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 131 213 (accept_3_4 16 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 131 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 15 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 131 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 14 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 131 213 (accept_3_4 13 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 131 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 12 131 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 131 213
  (Polychromatic418967fa.accept_9_2_5_6_1_536 11 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 131 213 (accept_3_4 10 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  131 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 9 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 131 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 131 213 (accept_3_4 7 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 131 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 131 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 131 213
  (Polychromatic418967fa.accept_11_5_10_4_1_1157 5 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 131 213 (accept_3_4 4 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  131 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 3 131 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 131 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 131 213 (accept_3_4 1 131 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 131
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 84 130 213 (Eq.refl
  Bool.true) (allA_succ_of_accept 83 130 213 (accept_3_5 83 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 130 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 82 130 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 130 213 (Polychromatic418967fa.accept_15_6_10_3_1_2844 81 130
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 130 213 (accept_3_5 80 130
  213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 130 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 79 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 130 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 78 130 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 130 213 (accept_3_5 77 130 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 130 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 76 130 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 130 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 75
  130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 130 213 (accept_3_5 74
  130 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 130 213
  (Polychromatic418967fa.accept_6_1_4_3_1_14 73 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 130 213 (Polychromatic418967fa.accept_20_12_10_13_1_9747 72 130 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 130 213 (accept_3_5 71 130 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 130 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 70 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 130 213
  (Polychromatic418967fa.accept_7_6_4_3_1_266 69 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 130 213 (accept_3_5 68 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 130 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 130 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 66 130 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 130 213 (accept_3_5 65 130 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 130 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 64 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 130 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 130 213 (accept_3_5 62 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 130 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 130 213 (Polychromatic418967fa.accept_18_6_4_15_1_2276 60 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 130 213 (accept_3_5 59 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 130 213 (Polychromatic418967fa.accept_15_13_10_3_1_1952 58 130
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 130 213
  (Polychromatic418967fa.accept_7_1_4_3_1_21 57 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 130 213 (accept_3_5 56 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 130 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 130 213 (Polychromatic418967fa.accept_12_6_10_9_1_531 54 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 130 213 (accept_3_5 53 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 130 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 52 130 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 130 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 130 213 (accept_3_5 50 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 130 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 130 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 48 130 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 130 213 (accept_3_5 47 130 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 130 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 46 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 130 213
  (Polychromatic418967fa.accept_16_13_2_5_1_3336 45 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 130 213 (accept_3_5 44 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 130 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 130 213 (Polychromatic418967fa.accept_12_6_10_9_1_531 42 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 130 213 (accept_3_5 41 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 130 213 (Polychromatic418967fa.accept_19_2_16_4_1_8525 40 130
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 130 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 130 213 (accept_3_5 38 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 130 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 130 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 36 130 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 130 213 (accept_3_5 35 130 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 130 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 34 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 130 213
  (Polychromatic418967fa.accept_21_12_4_3_1_4924 33 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 130 213 (accept_3_5 32 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 130 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 130 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 30 130 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 130 213 (accept_3_5 29 130 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 130 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 28 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 130 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 130 213 (accept_3_5 26 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 130 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 130 213 (Polychromatic418967fa.accept_11_2_9_4_1_310 24 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 130 213 (accept_3_5 23 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 130 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 22 130 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 130 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 21 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 130 213 (accept_3_5 20 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 130 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 130 213 (Polychromatic418967fa.accept_12_6_10_9_1_531 18 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 130 213 (accept_3_5 17 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 130 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 16 130 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 130 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 130 213 (accept_3_5 14 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 130 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 130 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 12 130 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 130 213 (accept_3_5 11 130 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 130 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 10 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 130 213
  (Polychromatic418967fa.accept_15_9_10_3_1_2845 9 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 130 213 (accept_3_5 8 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  130 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 130 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 6 130 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 130 213 (accept_3_5 5 130 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 130 213 (Polychromatic418967fa.accept_22_4_20_15_1_7892 4 130 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 130 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 3 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 130 213 (accept_3_5 2 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  130 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 130 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 130 213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 85 129 213 (Eq.refl Bool.true) (allA_succ_of_gcd 84 129 213 3 28 43 71 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 129 213
  (Polychromatic418967fa.accept_9_2_3_6_1_88 83 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 129 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 82 129 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 129 213 3 27 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 129 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 80
  129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 129 213
  (Polychromatic418967fa.accept_9_7_3_6_1_270 79 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 129 213 3 26 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 129 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 77 129 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 129 213 (Polychromatic418967fa.accept_8_4_1_5_1_186
  76 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 129 213 3 25 43 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 129 213
  (Polychromatic418967fa.accept_9_2_3_6_1_88 74 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 129 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 73 129 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 129 213 3 24 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 129 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 71
  129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 129 213
  (Polychromatic418967fa.accept_9_7_3_6_1_270 70 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 129 213 3 23 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 129 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 68 129 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 129 213 (Polychromatic418967fa.accept_9_4_3_6_1_532
  67 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 129 213 3 22 43 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 129 213
  (Polychromatic418967fa.accept_9_2_3_6_1_88 65 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 129 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 64 129 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 129 213 3 21 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 129 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 62
  129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 129 213
  (Polychromatic418967fa.accept_9_7_3_6_1_270 61 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 129 213 3 20 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 129 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 59 129 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 129 213 (Polychromatic418967fa.accept_9_4_3_6_1_532
  58 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 129 213 3 19 43 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 129 213
  (Polychromatic418967fa.accept_9_2_3_6_1_88 56 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 129 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 55 129 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 129 213 3 18 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 129 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 53
  129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 129 213
  (Polychromatic418967fa.accept_8_4_1_5_1_186 52 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 129 213 3 17 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 129 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 50 129 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 129 213 (Polychromatic418967fa.accept_9_4_3_6_1_532
  49 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 129 213 3 16 43 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 129 213
  (Polychromatic418967fa.accept_9_2_3_6_1_88 47 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 129 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 46 129 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 129 213 3 15 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 129 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 44
  129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 129 213
  (Polychromatic418967fa.accept_9_7_3_6_1_270 43 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 129 213 3 14 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 129 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 41 129 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 129 213 (Polychromatic418967fa.accept_9_4_3_6_1_532
  40 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 129 213 3 13 43 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 129 213
  (Polychromatic418967fa.accept_9_2_3_6_1_88 38 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 129 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 37 129 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 129 213 3 12 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 129 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 35
  129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 129 213
  (Polychromatic418967fa.accept_9_7_3_6_1_270 34 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 129 213 3 11 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 129 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 32 129 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 129 213 (Polychromatic418967fa.accept_9_4_3_6_1_532
  31 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 129 213 3 10 43 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 129 213
  (Polychromatic418967fa.accept_9_2_3_6_1_88 29 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 129 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 28 129 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 129 213 3 9 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 129 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 26
  129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 129 213
  (Polychromatic418967fa.accept_9_7_3_6_1_270 25 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 129 213 3 8 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 129 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 23 129 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 129 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 22 129 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 129 213 3 7 43 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 129 213
  (Polychromatic418967fa.accept_8_4_1_5_1_186 20 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 129 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 19 129 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 129 213 3 6 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 129 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 17
  129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 129 213
  (Polychromatic418967fa.accept_9_7_3_6_1_270 16 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 129 213 3 5 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 129 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 14 129 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 129 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 13 129 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 129 213 3 4 43 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 129 213
  (Polychromatic418967fa.accept_9_2_3_6_1_88 11 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 129 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 10 129 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 129 213 3 3 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 129 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 8 129 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 129 213
  (Polychromatic418967fa.accept_9_7_3_6_1_270 7 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 129 213 3 2 43 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 129 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 5 129 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 129 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 4 129 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 129 213 3 1 43 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 129 213
  (Polychromatic418967fa.accept_9_2_3_6_1_88 2 129 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 129 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 1 129 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 129
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 86 128 213
  (Eq.refl Bool.true) (allA_succ_of_accept 85 128 213 (accept_3_4 85 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 128 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 84 128 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 128 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 83 128 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 128 213 (accept_3_4 82 128 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 128 213 (Polychromatic418967fa.accept_10_1_8_3_1_947
  81 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 128 213
  (Polychromatic418967fa.accept_9_8_2_6_1_875 80 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 128 213 (accept_3_4 79 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 128 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 78 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 128 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 77 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 128 213 (accept_3_4 76 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 128 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 75 128 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 128 213
  (Polychromatic418967fa.accept_11_8_7_4_1_3011 74 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 128 213 (accept_3_4 73 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 128 213 (Polychromatic418967fa.accept_13_7_11_5_1_2302 72 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 128 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 128 213 (accept_3_4 70 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 128 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 69 128 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 128 213
  (Polychromatic418967fa.accept_7_5_2_3_1_106 68 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 128 213 (accept_3_4 67 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 128 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 66 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 128 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 65 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 128 213 (accept_3_4 64 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 128 213 (Polychromatic418967fa.accept_11_8_7_4_1_3011 63 128 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 128 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 62 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 128 213 (accept_3_4 61 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 128 213 (Polychromatic418967fa.accept_21_18_2_3_1_9685 60 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 128 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 128 213 (accept_3_4 58 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 128 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 57 128 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 128 213
  (Polychromatic418967fa.accept_10_6_8_3_1_930 56 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 128 213 (accept_3_4 55 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 128 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 54 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 128 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 128 213 (accept_3_4 52 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 128 213 (Polychromatic418967fa.accept_10_1_8_3_1_947 51 128 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 128 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 50 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 128 213 (accept_3_4 49 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 128 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 48 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 128 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 128 213 (accept_3_4 46 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 128 213 (Polychromatic418967fa.accept_10_5_8_3_1_229 45 128 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 128 213
  (Polychromatic418967fa.accept_9_8_2_6_1_875 44 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 128 213 (accept_3_4 43 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 128 213 (Polychromatic418967fa.accept_12_6_8_9_1_553 42 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 128 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 128 213 (accept_3_4 40 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 128 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 39 128 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 128 213
  (Polychromatic418967fa.accept_20_18_8_13_1_6761 38 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 128 213 (accept_3_4 37 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 128 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 36 128 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 128 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 128 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 128 213 (accept_3_4 34 128 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 128 213 (Polychromatic418967fa.accept_7_5_2_3_1_106
  33 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 128 213
  (Polychromatic418967fa.accept_9_5_2_6_1_265 32 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 128 213 (accept_3_4 31 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 128 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 30 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 128 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 128 213 (accept_3_4 28 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 128 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 27 128 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 128 213
  (Polychromatic418967fa.accept_7_5_2_3_1_106 26 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 128 213 (accept_3_4 25 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 128 213 (Polychromatic418967fa.accept_15_9_8_3_1_557 24 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 128 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 128 213 (accept_3_4 22 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 128 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 21 128 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 128 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 20 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 128 213 (accept_3_4 19 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 128 213 (Polychromatic418967fa.accept_12_6_8_9_1_553 18 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 128 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 128 213 (accept_3_4 16 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 128 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 15 128 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 128 213
  (Polychromatic418967fa.accept_9_5_2_6_1_265 14 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 128 213 (accept_3_4 13 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 128 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 12 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 128 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 128 213 (accept_3_4 10 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 128 213 (Polychromatic418967fa.accept_15_9_8_3_1_557 9 128 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 128 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 8 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 128 213 (accept_3_4 7 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  128 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 6 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 128 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 128 213 (accept_3_4 4 128 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 128 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 3 128 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 128 213
  (Polychromatic418967fa.accept_19_2_14_4_1_4195 2 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 128 213 (accept_3_4 1 128 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 128
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 87 127 213
  (Eq.refl Bool.true) (allA_succ_of_accept 86 127 213 (accept_3_5 86 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 127 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 85 127 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 127 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 84 127 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 127 213 (accept_3_5 83 127 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 127 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 82
  127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 127 213
  (Polychromatic418967fa.accept_7_4_1_3_1_277 81 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 127 213 (accept_3_5 80 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 127 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 79 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 127 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 127 213 (accept_3_5 77 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 127 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 127 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 127 213
  (Polychromatic418967fa.accept_7_5_1_3_1_103 75 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 127 213 (accept_3_5 74 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 127 213 (Polychromatic418967fa.accept_13_8_10_5_1_977 73 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 127 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 72 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 127 213 (accept_3_5 71 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 127 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 127 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 127 213
  (Polychromatic418967fa.accept_13_4_10_5_1_1644 69 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 127 213 (accept_3_5 68 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 127 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 67 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 127 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 127 213 (accept_3_5 65 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 127 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 127 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 127 213
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 63 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 127 213 (accept_3_5 62 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 127 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 61 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 127 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 60 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 127 213 (accept_3_5 59 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 127 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 127 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 127 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 57 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 127 213 (accept_3_5 56 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 127 213 (Polychromatic418967fa.accept_10_5_7_3_1_561 55 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 127 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 127 213 (accept_3_5 53 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 127 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 127 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 127 213
  (Polychromatic418967fa.accept_7_2_1_3_1_102 51 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 127 213 (accept_3_5 50 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 127 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 49 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 127 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 48 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 127 213 (accept_3_5 47 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 127 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 127 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 127 213
  (Polychromatic418967fa.accept_10_5_7_3_1_561 45 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 127 213 (accept_3_5 44 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 127 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 43 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 127 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 127 213 (accept_3_5 41 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 127 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 127 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 127 213
  (Polychromatic418967fa.accept_7_4_1_3_1_277 39 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 127 213 (accept_3_5 38 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 127 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 37 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 127 213 (Polychromatic418967fa.accept_10_6_7_3_1_547 36 127 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 127 213 (accept_3_5 35 127 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 127 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 127 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 127 213
  (Polychromatic418967fa.accept_7_5_1_3_1_103 33 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 127 213 (accept_3_5 32 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 127 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 31 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 127 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 127 213 (accept_3_5 29 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 127 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 127 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 127 213
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 27 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 127 213 (accept_3_5 26 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 127 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 25 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 127 213 (Polychromatic418967fa.accept_10_4_7_3_1_54 24 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 127 213 (accept_3_5 23 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 127 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 127 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 127 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 21 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 127 213 (accept_3_5 20 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 127 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 19 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 127 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 127 213 (accept_3_5 17 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 127 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 127 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 127 213
  (Polychromatic418967fa.accept_10_5_7_3_1_561 15 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 127 213 (accept_3_5 14 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 127 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 13 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 127 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 12 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 127 213 (accept_3_5 11 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 127 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 127 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 127 213
  (Polychromatic418967fa.accept_7_2_1_3_1_102 9 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 127 213 (accept_3_5 8 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  127 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 7 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 127 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 127 213 (accept_3_5 5 127 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 127 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 127 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 127 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 3 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 127 213 (accept_3_5 2 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  127 213 (Polychromatic418967fa.accept_16_1_15_5_1_708 1 127 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 127 213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 88 126 213 (Eq.refl Bool.true) (allA_succ_of_gcd 87 126 213 3 29 42 71 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 126 213
  (Polychromatic418967fa.accept_12_2_6_9_1_19 86 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 126 213 (Polychromatic418967fa.accept_15_10_6_3_1_1160 85 126 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 126 213 3 28 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 126 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 83
  126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 126 213
  (Polychromatic418967fa.accept_12_10_6_9_1_549 82 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 126 213 3 27 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 126 213 (Polychromatic418967fa.accept_12_8_6_9_1_1608 80 126 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 126 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 79 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 126 213 3 26 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 126 213 (Polychromatic418967fa.accept_10_7_6_3_1_927 77 126 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 126 213 (Polychromatic418967fa.accept_11_10_5_4_1_711
  76 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 126 213 3 25 42 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 126 213
  (Polychromatic418967fa.accept_12_2_6_9_1_19 74 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 126 213 (Polychromatic418967fa.accept_16_9_14_5_1_2239 73 126 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 126 213 3 24 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 126 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 71
  126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 126 213
  (Polychromatic418967fa.accept_12_10_6_9_1_549 70 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 126 213 3 23 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 126 213 (Polychromatic418967fa.accept_10_8_6_3_1_1394 68 126 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 126 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 67 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 126 213 3 22 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 126 213 (Polychromatic418967fa.accept_11_10_5_4_1_711 65 126 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 126 213
  (Polychromatic418967fa.accept_12_4_6_9_1_548 64 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 126 213 3 21 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 126 213 (Polychromatic418967fa.accept_12_2_6_9_1_19 62 126 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 126 213 (Polychromatic418967fa.accept_15_1_6_3_1_2827
  61 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 126 213 3 20 42 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 126 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 126 213 (Polychromatic418967fa.accept_10_8_6_3_1_1394 58 126 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 126 213 3 19 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 126 213 (Polychromatic418967fa.accept_12_8_6_9_1_1608
  56 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 126 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 55 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 126 213 3 18 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 126 213 (Polychromatic418967fa.accept_13_1_9_5_1_1598 53 126 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 126 213
  (Polychromatic418967fa.accept_12_4_6_9_1_548 52 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 126 213 3 17 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 126 213 (Polychromatic418967fa.accept_12_2_6_9_1_19 50 126 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 126 213 (Polychromatic418967fa.accept_10_9_6_3_1_545
  49 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 126 213 3 16 42 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 126 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 126 213 (Polychromatic418967fa.accept_12_10_6_9_1_549 46 126 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 126 213 3 15 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 126 213 (Polychromatic418967fa.accept_12_8_6_9_1_1608
  44 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 126 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 43 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 126 213 3 14 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 126 213 (Polychromatic418967fa.accept_13_2_9_5_1_959 41 126 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 126 213 (Polychromatic418967fa.accept_12_4_6_9_1_548
  40 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 126 213 3 13 42 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 126 213
  (Polychromatic418967fa.accept_10_8_6_3_1_1394 38 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 126 213 (Polychromatic418967fa.accept_10_7_6_3_1_927 37 126 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 126 213 3 12 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 126 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 35
  126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 126 213
  (Polychromatic418967fa.accept_12_10_6_9_1_549 34 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 126 213 3 11 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 126 213 (Polychromatic418967fa.accept_11_10_5_4_1_711 32 126 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 126 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 31 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 126 213 3 10 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 126 213 (Polychromatic418967fa.accept_10_9_6_3_1_545 29 126 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 126 213 (Polychromatic418967fa.accept_10_8_6_3_1_1394
  28 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 126 213 3 9 42 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 126 213
  (Polychromatic418967fa.accept_12_2_6_9_1_19 26 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 126 213 (Polychromatic418967fa.accept_15_10_6_3_1_1160 25 126 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 126 213 3 8 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 126 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 23
  126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 126 213
  (Polychromatic418967fa.accept_12_10_6_9_1_549 22 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 126 213 3 7 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 126 213 (Polychromatic418967fa.accept_12_8_6_9_1_1608 20 126 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 126 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 126 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 126 213 3 6 42 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 126 213
  (Polychromatic418967fa.accept_10_7_6_3_1_927 17 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 126 213 (Polychromatic418967fa.accept_12_4_6_9_1_548 16 126 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 126 213 3 5 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 126 213 (Polychromatic418967fa.accept_12_2_6_9_1_19 14
  126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 126 213
  (Polychromatic418967fa.accept_24_13_6_21_1_12601 13 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 126 213 3 4 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 126 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 126 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 126 213
  (Polychromatic418967fa.accept_11_10_5_4_1_711 10 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 126 213 3 3 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 126 213 (Polychromatic418967fa.accept_10_8_6_3_1_1394 8 126 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 126 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 126 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 126 213 3 2 42 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 126 213
  (Polychromatic418967fa.accept_15_5_6_3_1_525 5 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 126 213 (Polychromatic418967fa.accept_12_4_6_9_1_548 4 126 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 126 213 3 1 42 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 126 213 (Polychromatic418967fa.accept_12_2_6_9_1_19 2 126 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 126 213
  (Polychromatic418967fa.accept_13_1_9_5_1_1598 1 126 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 126 213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  89 125 213 (Eq.refl Bool.true) (allA_succ_of_accept 88 125 213 (accept_3_4 88 125 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 125 213 (Polychromatic418967fa.accept_10_7_5_3_1_542 87 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 125 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 86 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 125 213 (accept_3_4 85 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 125 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 84 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 125 213 (Polychromatic418967fa.accept_9_2_8_6_1_79 83 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 125 213 (accept_3_4 82 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 125 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 81 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 125 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 80 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 125 213 (accept_3_4 79 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 125 213 (Polychromatic418967fa.accept_10_8_5_3_1_543 78 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 125 213 (Polychromatic418967fa.accept_9_5_8_6_1_281 77 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 125 213 (accept_3_4 76 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 125 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 75 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 125 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 74 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 125 213 (accept_3_4 73 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 125 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 72 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 125 213 (Polychromatic418967fa.accept_17_3_6_9_1_2761 71 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 125 213 (accept_3_4 70 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 125 213 (Polychromatic418967fa.accept_15_9_5_3_1_554 69 125
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 125 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 68 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 125 213 (accept_3_4 67 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 125 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 66 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 125 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 65 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 125 213 (accept_3_4 64 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 125 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 63 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 125 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 62 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 125 213 (accept_3_4 61 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 125 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 60 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 125 213 (Polychromatic418967fa.accept_9_5_8_6_1_281 59 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 125 213 (accept_3_4 58 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 125 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 57 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 125 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 56 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 125 213 (accept_3_4 55 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 125 213 (Polychromatic418967fa.accept_15_9_5_3_1_554 54 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 125 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 53 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 125 213 (accept_3_4 52 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 125 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 51 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 125 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 50 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 125 213 (accept_3_4 49 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 125 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 48 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 125 213 (Polychromatic418967fa.accept_9_2_8_6_1_79 47 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 125 213 (accept_3_4 46 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 125 213 (Polychromatic418967fa.accept_18_9_17_15_1_2267 45 125 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 125 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 125 213 (accept_3_4 43 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 125 213 (Polychromatic418967fa.accept_10_2_5_3_1_1408 42 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 125 213 (Polychromatic418967fa.accept_9_5_8_6_1_281 41 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 125 213 (accept_3_4 40 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 125 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 39 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 125 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 38 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 125 213 (accept_3_4 37 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 125 213 (Polychromatic418967fa.accept_13_10_8_5_1_1616 36 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 125 213 (Polychromatic418967fa.accept_19_16_11_4_1_1845 35 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 125 213 (accept_3_4 34 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 125 213 (Polychromatic418967fa.accept_16_1_13_5_1_2280 33 125
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 125 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 125 213 (accept_3_4 31 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 125 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 30 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 125 213 (Polychromatic418967fa.accept_9_2_8_6_1_79 29 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 125 213 (accept_3_4 28 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 125 213 (Polychromatic418967fa.accept_10_7_5_3_1_542 27 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 125 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 26 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 125 213 (accept_3_4 25 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 125 213 (Polychromatic418967fa.accept_14_10_13_3_1_2552 24 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 125 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 23 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 125 213 (accept_3_4 22 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 125 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 21 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 125 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 125 213 (accept_3_4 19 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 125 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 18 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 125 213 (Polychromatic418967fa.accept_10_7_5_3_1_542 17 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 125 213 (accept_3_4 16 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 125 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 15 125
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 125 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 14 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 125 213 (accept_3_4 13 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 125 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 12 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 125 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 11 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 125 213 (accept_3_4 10 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 125 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 9 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 125 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 125 213 (accept_3_4 7 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  125 213 (Polychromatic418967fa.accept_15_6_5_3_1_1988 6 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 125 213 (Polychromatic418967fa.accept_9_5_8_6_1_281 5 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 125 213 (accept_3_4 4 125 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 125 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 3 125 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 125 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 2 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 125 213 (accept_3_4 1 125 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 125
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 90 124 213
  (Eq.refl Bool.true) (allA_succ_of_accept 89 124 213 (accept_3_5 89 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 124 213 (Polychromatic418967fa.accept_16_8_12_5_1_200 88 124 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 124 213 (Polychromatic418967fa.accept_10_7_4_3_1_560 87 124
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 124 213 (accept_3_5 86 124
  213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 124 213
  (Polychromatic418967fa.accept_6_1_4_3_1_14 85 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 124 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 84 124 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 124 213 (accept_3_5 83 124 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 124 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 82 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 124 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 81
  124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 124 213 (accept_3_5 80
  124 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 124 213
  (Polychromatic418967fa.accept_6_1_4_3_1_14 79 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 124 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 78 124 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 124 213 (accept_3_5 77 124 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 124 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 76 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 124 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 75
  124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 124 213 (accept_3_5 74
  124 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 124 213
  (Polychromatic418967fa.accept_6_1_4_3_1_14 73 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 124 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 72 124 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 124 213 (accept_3_5 71 124 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 124 213 (Polychromatic418967fa.accept_19_13_10_4_1_4258 70 124 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 124 213
  (Polychromatic418967fa.accept_10_9_4_3_1_539 69 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 124 213 (accept_3_5 68 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 124 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 124 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 66 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 124 213 (accept_3_5 65 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 124 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 64 124 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 124 213
  (Polychromatic418967fa.accept_13_11_7_5_1_2314 63 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 124 213 (accept_3_5 62 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 124 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 124 213 (Polychromatic418967fa.accept_18_6_16_15_1_7287 60 124 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 124 213 (accept_3_5 59 124 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 124 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 58 124 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 124 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 57 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 124 213 (accept_3_5 56 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 124 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 124 213 (Polychromatic418967fa.accept_12_6_4_9_1_544 54 124 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 124 213 (accept_3_5 53 124 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 124 213 (Polychromatic418967fa.accept_15_7_4_3_1_1930 52 124
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 124 213
  (Polychromatic418967fa.accept_7_2_5_3_1_98 51 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 124 213 (accept_3_5 50 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 124 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 124 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 48 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 124 213 (accept_3_5 47 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 124 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 46 124 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 124 213
  (Polychromatic418967fa.accept_18_9_16_15_1_2241 45 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 124 213 (accept_3_5 44 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 124 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 124 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 124 213 (Polychromatic418967fa.accept_12_6_4_9_1_544 42 124
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 124 213 (accept_3_5 41 124
  213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 124 213
  (Polychromatic418967fa.accept_9_4_7_6_1_255 40 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 124 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 39 124 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 124 213 (accept_3_5 38 124 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 124 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 124 213 (Polychromatic418967fa.accept_7_1_5_3_1_268
  36 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 124 213 (accept_3_5 35
  124 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 124 213
  (Polychromatic418967fa.accept_19_15_10_4_1_9854 34 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 124 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 33 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 124 213 (accept_3_5 32 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 124 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 124 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 124 213
  (Polychromatic418967fa.accept_7_2_5_3_1_98 30 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 124 213 (accept_3_5 29 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 124 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 28 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 124 213 (Polychromatic418967fa.accept_10_7_4_3_1_560 27 124 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 124 213 (accept_3_5 26 124 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 124 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 124 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 124 213
  (Polychromatic418967fa.accept_13_11_7_5_1_2314 24 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 124 213 (accept_3_5 23 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 124 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 22 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 124 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 21 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 124 213 (accept_3_5 20 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 124 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 124 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 124 213
  (Polychromatic418967fa.accept_11_7_3_4_1_729 18 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 124 213 (accept_3_5 17 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 124 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 16 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 124 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 15 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 124 213 (accept_3_5 14 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 124 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 124 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 124 213
  (Polychromatic418967fa.accept_9_3_7_6_1_76 12 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 124 213 (accept_3_5 11 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 124 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 10 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 124 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 9 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 124 213 (accept_3_5 8 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 124 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 124 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 124 213
  (Polychromatic418967fa.accept_12_6_4_9_1_544 6 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 124 213 (accept_3_5 5 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  124 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 4 124 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 124 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 3 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 124 213 (accept_3_5 2 124 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 124 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 124 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 124
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 91 123 213
  (Eq.refl Bool.true) (allA_succ_of_gcd 90 123 213 3 30 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 123 213 (Polychromatic418967fa.accept_12_5_3_9_1_541 89 123 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 123 213
  (Polychromatic418967fa.accept_13_10_6_5_1_2297 88 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 123 213 3 29 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 123 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 86 123 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 123 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 85
  123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 123 213 3 28 41 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 123 213
  (Polychromatic418967fa.accept_7_6_4_3_1_266 83 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 123 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 123 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 123 213 3 27 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 123 213 (Polychromatic418967fa.accept_17_12_4_9_1_3889
  80 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 123 213
  (Polychromatic418967fa.accept_12_7_3_9_1_999 79 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 123 213 3 26 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 123 213 (Polychromatic418967fa.accept_12_5_3_9_1_541 77 123 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 123 213 (Polychromatic418967fa.accept_7_6_4_3_1_266
  76 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 123 213 3 25 41 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 123 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 123 213 (Polychromatic418967fa.accept_12_1_3_9_1_174 73 123 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 123 213 3 24 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 123 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 71
  123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 123 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 70 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 123 213 3 23 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 123 213 (Polychromatic418967fa.accept_13_3_6_5_1_2336 68 123 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 123 213
  (Polychromatic418967fa.accept_12_7_3_9_1_999 67 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 123 213 3 22 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 123 213 (Polychromatic418967fa.accept_12_5_3_9_1_541 65 123 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 123 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 64
  123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 123 213 3 21 41 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 123 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 123 213 (Polychromatic418967fa.accept_11_6_2_4_1_1703 61 123 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 123 213 3 20 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 123 213 (Polychromatic418967fa.accept_12_11_3_9_1_1630
  59 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 123 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 58 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 123 213 3 19 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 123 213 (Polychromatic418967fa.accept_13_4_6_5_1_2333 56 123 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 123 213
  (Polychromatic418967fa.accept_7_6_4_3_1_266 55 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 123 213 3 18 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 123 213 (Polychromatic418967fa.accept_11_9_2_4_1_707 53 123 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 123 213
  (Polychromatic418967fa.accept_19_14_9_4_1_7029 52 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 123 213 3 17 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 123 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 123 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 123 213 (Polychromatic418967fa.accept_12_1_3_9_1_174
  49 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 123 213 3 16 41 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 123 213
  (Polychromatic418967fa.accept_12_11_3_9_1_1630 47 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 123 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 123 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 123 213 3 15 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 123 213 (Polychromatic418967fa.accept_20_4_3_13_1_8257
  44 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 123 213
  (Polychromatic418967fa.accept_7_1_4_3_1_21 43 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 123 213 3 14 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 123 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 41 123 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 123 213 (Polychromatic418967fa.accept_13_1_6_5_1_1610
  40 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 123 213 3 13 41 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 123 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 123 213 (Polychromatic418967fa.accept_12_1_3_9_1_174 37 123 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 123 213 3 12 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 123 213 (Polychromatic418967fa.accept_12_11_3_9_1_1630
  35 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 123 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 34 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 123 213 3 11 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 123 213 (Polychromatic418967fa.accept_19_13_9_4_1_4309 32 123 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 123 213
  (Polychromatic418967fa.accept_11_9_2_4_1_707 31 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 123 213 3 10 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 123 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 29 123 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 123 213 (Polychromatic418967fa.accept_11_6_2_4_1_1703
  28 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 123 213 3 9 41 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 123 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 123 213 (Polychromatic418967fa.accept_12_1_3_9_1_174 25 123 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 123 213 3 8 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 123 213 (Polychromatic418967fa.accept_12_11_3_9_1_1630
  23 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 123 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 22 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 123 213 3 7 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 123 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 20 123 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 123 213 (Polychromatic418967fa.accept_12_7_3_9_1_999 19 123
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 123 213 3 6 41 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 123 213
  (Polychromatic418967fa.accept_11_6_2_4_1_1703 17 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 123 213 (Polychromatic418967fa.accept_13_3_6_5_1_2336 16 123 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 123 213 3 5 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 123 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 14
  123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 123 213
  (Polychromatic418967fa.accept_7_6_4_3_1_266 13 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 123 213 3 4 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 123 213 (Polychromatic418967fa.accept_12_11_3_9_1_1630 11 123 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 123 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 123 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 123 213 3 3 41 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 123 213
  (Polychromatic418967fa.accept_7_1_4_3_1_21 8 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 123 213 (Polychromatic418967fa.accept_12_7_3_9_1_999 7 123 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 123 213 3 2 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 123 213 (Polychromatic418967fa.accept_12_5_3_9_1_541 5 123 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 123 213
  (Polychromatic418967fa.accept_13_4_6_5_1_2333 4 123 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 123 213 3 1 41 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 123 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 123 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 123 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 1 123 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 123
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 92 122 213
  (Eq.refl Bool.true) (allA_succ_of_accept 91 122 213 (accept_3_4 91 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 90 122 213 (Polychromatic418967fa.accept_12_6_2_9_1_537 90 122 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 122 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 89 122 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 122 213 (accept_3_4 88 122 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 122 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 87
  122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 122 213
  (Polychromatic418967fa.accept_17_1_3_9_1_958 86 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 122 213 (accept_3_4 85 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 122 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 84 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 122 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 83 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 122 213 (accept_3_4 82 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 122 213 (Polychromatic418967fa.accept_10_1_2_3_1_1910 81 122 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 122 213
  (Polychromatic418967fa.accept_9_8_5_6_1_538 80 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 122 213 (accept_3_4 79 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 122 213 (Polychromatic418967fa.accept_12_6_2_9_1_537 78 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 122 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 77 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 122 213 (accept_3_4 76 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 122 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 122 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 122 213
  (Polychromatic418967fa.accept_9_2_5_6_1_536 74 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 122 213 (accept_3_4 73 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 122 213 (Polychromatic418967fa.accept_15_12_2_3_1_1146 72 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 122 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 122 213 (accept_3_4 70 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 122 213 (Polychromatic418967fa.accept_14_13_10_3_1_1037 69 122 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 122 213
  (Polychromatic418967fa.accept_23_22_7_6_1_5838 68 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 122 213 (accept_3_4 67 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 122 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 66 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 122 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 65 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 122 213 (accept_3_4 64 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 122 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 122 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 122 213
  (Polychromatic418967fa.accept_9_8_5_6_1_538 62 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 122 213 (accept_3_4 61 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 122 213 (Polychromatic418967fa.accept_16_12_10_5_1_5457 60 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 122 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 122 213 (accept_3_4 58 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 122 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 57 122 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 122 213
  (Polychromatic418967fa.accept_9_2_5_6_1_536 56 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 122 213 (accept_3_4 55 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 122 213 (Polychromatic418967fa.accept_12_6_2_9_1_537 54 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 122 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 122 213 (accept_3_4 52 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 122 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 122 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 122 213
  (Polychromatic418967fa.accept_15_5_2_3_1_4876 50 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 122 213 (accept_3_4 49 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 122 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 48 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 122 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 122 213 (accept_3_4 46 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 122 213 (Polychromatic418967fa.accept_10_5_2_3_1_239 45 122 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 122 213
  (Polychromatic418967fa.accept_9_8_5_6_1_538 44 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 122 213 (accept_3_4 43 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 122 213 (Polychromatic418967fa.accept_12_6_2_9_1_537 42 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 122 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 122 213 (accept_3_4 40 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 122 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 122 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 122 213
  (Polychromatic418967fa.accept_9_2_5_6_1_536 38 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 122 213 (accept_3_4 37 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 122 213 (Polychromatic418967fa.accept_19_17_8_4_1_4212 36 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 122 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 122 213 (accept_3_4 34 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 122 213 (Polychromatic418967fa.accept_19_14_8_4_1_2961 33 122 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 122 213
  (Polychromatic418967fa.accept_19_13_8_4_1_7047 32 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 122 213 (accept_3_4 31 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 122 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 30 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 122 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 122 213 (accept_3_4 28 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 122 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 122 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 122 213
  (Polychromatic418967fa.accept_9_8_5_6_1_538 26 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 122 213 (accept_3_4 25 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 122 213 (Polychromatic418967fa.accept_19_5_8_4_1_4289 24 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 122 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 23 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 122 213 (accept_3_4 22 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 122 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 21 122 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 122 213
  (Polychromatic418967fa.accept_9_2_5_6_1_536 20 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 122 213 (accept_3_4 19 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 122 213 (Polychromatic418967fa.accept_12_6_2_9_1_537 18 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 122 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 122 213 (accept_3_4 16 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 122 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 122 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 122 213
  (Polychromatic418967fa.accept_15_14_2_3_1_1980 14 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 122 213 (accept_3_4 13 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 122 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 12 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 122 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 122 213 (accept_3_4 10 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 122 213 (Polychromatic418967fa.accept_19_9_8_4_1_7046 9 122 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 122 213
  (Polychromatic418967fa.accept_9_8_5_6_1_538 8 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 122 213 (accept_3_4 7 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  122 213 (Polychromatic418967fa.accept_12_6_2_9_1_537 6 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 122 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 122 213 (accept_3_4 4 122 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 122 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 122 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 122 213
  (Polychromatic418967fa.accept_9_2_5_6_1_536 2 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 122 213 (accept_3_4 1 122 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 122
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 93 121 213
  (Eq.refl Bool.true) (allA_succ_of_accept 92 121 213 (accept_3_5 92 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 121 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 91 121 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 121 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 90 121 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 121 213 (accept_3_5 89 121 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 121 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 88
  121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 121 213
  (Polychromatic418967fa.accept_12_3_1_9_1_202 87 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 121 213 (accept_3_5 86 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 121 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 85 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 121 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 84 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 121 213 (accept_3_5 83 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 121 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 82 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 121 213
  (Polychromatic418967fa.accept_15_6_1_3_1_2852 81 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 121 213 (accept_3_5 80 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 121 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 79 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 121 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 78 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 121 213 (accept_3_5 77 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 121 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 121 213
  (Polychromatic418967fa.accept_7_5_2_3_1_106 75 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 121 213 (accept_3_5 74 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 121 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 73 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 121 213 (Polychromatic418967fa.accept_10_2_1_3_1_233 72 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 121 213 (accept_3_5 71 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 121 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 70 121 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 121 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 69 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 121 213 (accept_3_5 68 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 121 213 (Polychromatic418967fa.accept_13_2_4_5_1_3152 67 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 121 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 66 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 121 213 (accept_3_5 65 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 121 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 121 213
  (Polychromatic418967fa.accept_12_3_1_9_1_202 63 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 121 213 (accept_3_5 62 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 121 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 61 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 121 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 60 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 121 213 (accept_3_5 59 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 121 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 58 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 121 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 57 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 121 213 (accept_3_5 56 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 121 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 55 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 121 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 54 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 121 213 (accept_3_5 53 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 121 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 121 213
  (Polychromatic418967fa.accept_12_3_1_9_1_202 51 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 121 213 (accept_3_5 50 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 121 213 (Polychromatic418967fa.accept_13_10_4_5_1_2331 49 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 121 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 48 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 121 213 (accept_3_5 47 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 121 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 121 213
  (Polychromatic418967fa.accept_13_6_4_5_1_2330 45 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 121 213 (accept_3_5 44 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 121 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 43 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 121 213 (Polychromatic418967fa.accept_10_2_1_3_1_233 42 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 121 213 (accept_3_5 41 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 121 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 121 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 121 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 39 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 121 213 (accept_3_5 38 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 121 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 37 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 121 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 36 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 121 213 (accept_3_5 35 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 121 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 121 213
  (Polychromatic418967fa.accept_7_5_2_3_1_106 33 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 121 213 (accept_3_5 32 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 121 213 (Polychromatic418967fa.accept_19_12_7_4_1_9873 31 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 121 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 30 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 121 213 (accept_3_5 29 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 121 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 121 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 27 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 121 213 (accept_3_5 26 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 121 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 25 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 121 213 (Polychromatic418967fa.accept_17_7_2_9_1_6396 24 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 121 213 (accept_3_5 23 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 121 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 121 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 121 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 21 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 121 213 (accept_3_5 20 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 121 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 19 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 121 213 (Polychromatic418967fa.accept_10_8_1_3_1_1374 18 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 121 213 (accept_3_5 17 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 121 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 121 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 121 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 15 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 121 213 (accept_3_5 14 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 121 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 13 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 121 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 12 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 121 213 (accept_3_5 11 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 121 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 121 213
  (Polychromatic418967fa.accept_13_9_4_5_1_1651 9 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 121 213 (accept_3_5 8 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  121 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 7 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 121 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 6 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 121 213 (accept_3_5 5 121 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 121 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 121 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 121 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 3 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 121 213 (accept_3_5 2 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  121 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 1 121 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 121
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 94 120
  213 (Eq.refl Bool.true) (allA_succ_of_gcd 93 120 213 3 31 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 120 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 92 120 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 120 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 91 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 120 213 3 30 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 120 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 89 120 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 120 213 (Polychromatic418967fa.accept_7_4_1_3_1_277
  88 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 120 213 3 29 40 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 120 213
  (Polychromatic418967fa.accept_7_2_1_3_1_102 86 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 120 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 85 120 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 120 213 3 28 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 120 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 83
  120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 120 213
  (Polychromatic418967fa.accept_7_5_1_3_1_103 82 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 120 213 3 27 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 120 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 80 120 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 120 213 (Polychromatic418967fa.accept_7_2_1_3_1_102
  79 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 120 213 3 26 40 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 120 213
  (Polychromatic418967fa.accept_9_5_3_6_1_269 77 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 120 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 76 120 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 120 213 3 25 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 120 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 74
  120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 120 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 73 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 120 213 3 24 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 120 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 71 120 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 120 213 (Polychromatic418967fa.accept_9_7_3_6_1_270
  70 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 120 213 3 23 40 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 120 213
  (Polychromatic418967fa.accept_7_5_1_3_1_103 68 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 120 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 67 120 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 120 213 3 22 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 120 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 65
  120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 120 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 64 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 120 213 3 21 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 120 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 62 120 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 120 213 (Polychromatic418967fa.accept_7_5_1_3_1_103
  61 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 120 213 3 20 40 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 120 213
  (Polychromatic418967fa.accept_9_5_3_6_1_269 59 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 120 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 58 120 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 120 213 3 19 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 120 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 56
  120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 120 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 55 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 120 213 3 18 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 120 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 53 120 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 120 213 (Polychromatic418967fa.accept_9_7_3_6_1_270
  52 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 120 213 3 17 40 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 120 213
  (Polychromatic418967fa.accept_9_5_3_6_1_269 50 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 120 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 49 120 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 120 213 3 16 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 120 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 47
  120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 120 213
  (Polychromatic418967fa.accept_7_4_1_3_1_277 46 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 120 213 3 15 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 120 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 44 120 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 120 213 (Polychromatic418967fa.accept_9_7_3_6_1_270
  43 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 120 213 3 14 40 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 120 213
  (Polychromatic418967fa.accept_9_5_3_6_1_269 41 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 120 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 40 120 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 120 213 3 13 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 120 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 38
  120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 120 213
  (Polychromatic418967fa.accept_7_2_1_3_1_102 37 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 120 213 3 12 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 120 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 35 120 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 120 213 (Polychromatic418967fa.accept_9_7_3_6_1_270
  34 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 120 213 3 11 40 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 120 213
  (Polychromatic418967fa.accept_7_4_1_3_1_277 32 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 120 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 31 120 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 120 213 3 10 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 120 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 29
  120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 120 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 28 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 120 213 3 9 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 120 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 26 120 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 120 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 25 120 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 120 213 3 8 40 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 120 213
  (Polychromatic418967fa.accept_7_2_1_3_1_102 23 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 120 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 22 120 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 120 213 3 7 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 120 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 20
  120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 120 213
  (Polychromatic418967fa.accept_7_5_1_3_1_103 19 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 120 213 3 6 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 120 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 17 120 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 120 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 16 120 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 120 213 3 5 40 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 120 213
  (Polychromatic418967fa.accept_9_5_3_6_1_269 14 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 120 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 13 120 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 120 213 3 4 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 120 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 11
  120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 120 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 10 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 120 213 3 3 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 120 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 8 120 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 120 213 (Polychromatic418967fa.accept_9_7_3_6_1_270 7 120 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 120 213 3 2 40 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 120 213
  (Polychromatic418967fa.accept_7_5_1_3_1_103 5 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 120 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 4 120 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 120 213 3 1 40 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 120 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 2 120 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 120 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 1 120 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 120 213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 95 119 213 (Eq.refl Bool.true) (allA_succ_of_accept 94 119 213 (accept_3_4 94 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 119 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 93 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 119 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 92 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 119 213 (accept_3_4 91 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 119 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 119 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 89 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 119 213 (accept_3_4 88 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 119 213 (Polychromatic418967fa.accept_12_3_11_9_1_193 87 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 119 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 86 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 119 213 (accept_3_4 85 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 119 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 84 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 119 213 (Polychromatic418967fa.accept_25_8_19_13_1_12600 83 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 119 213 (accept_3_4 82 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 119 213 (Polychromatic418967fa.accept_13_3_2_5_1_1632 81 119
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 119 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 80 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 119 213 (accept_3_4 79 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 119 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 119 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 77 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 119 213 (accept_3_4 76 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 119 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 75 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 119 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 119 213 (accept_3_4 73 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 119 213 (Polychromatic418967fa.accept_13_7_2_5_1_2344 72 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 119 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 71 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 119 213 (accept_3_4 70 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 119 213 (Polychromatic418967fa.accept_13_4_2_5_1_4045 69 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 119 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 68 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 119 213 (accept_3_4 67 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 119 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 119 213 (Polychromatic418967fa.accept_19_8_5_4_1_4248 65 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 119 213 (accept_3_4 64 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 119 213 (Polychromatic418967fa.accept_12_3_11_9_1_193 63 119
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 119 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 119 213 (accept_3_4 61 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 119 213 (Polychromatic418967fa.accept_14_4_7_3_1_1718 60 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 119 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 59 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 119 213 (accept_3_4 58 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 119 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 57 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 119 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 56 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 119 213 (accept_3_4 55 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 119 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 119 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 53 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 119 213 (accept_3_4 52 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 119 213 (Polychromatic418967fa.accept_12_3_11_9_1_193 51 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 119 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 119 213 (accept_3_4 49 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 119 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 48 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 119 213 (Polychromatic418967fa.accept_15_2_14_3_1_1916 47 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 119 213 (accept_3_4 46 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 119 213 (Polychromatic418967fa.accept_18_9_11_15_1_4616 45 119
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 119 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 119 213 (accept_3_4 43 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 119 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 119 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 41 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 119 213 (accept_3_4 40 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 119 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 39 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 119 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 119 213 (accept_3_4 37 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 119 213 (Polychromatic418967fa.accept_10_6_9_3_1_935 36 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 119 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 35 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 119 213 (accept_3_4 34 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 119 213 (Polychromatic418967fa.accept_13_7_2_5_1_2344 33 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 119 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 119 213 (accept_3_4 31 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 119 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 119 213 (Polychromatic418967fa.accept_13_3_2_5_1_1632 29 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 119 213 (accept_3_4 28 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 119 213 (Polychromatic418967fa.accept_12_3_11_9_1_193 27 119
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 119 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 119 213 (accept_3_4 25 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 119 213 (Polychromatic418967fa.accept_10_4_9_3_1_1907 24 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 119 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 23 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 119 213 (accept_3_4 22 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 119 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 21 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 119 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 119 213 (accept_3_4 19 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 119 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 119 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 17 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 119 213 (accept_3_4 16 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 119 213 (Polychromatic418967fa.accept_12_3_11_9_1_193 15 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 119 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 119 213 (accept_3_4 13 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 119 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 12 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 119 213 (Polychromatic418967fa.accept_14_11_7_3_1_3416 11 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 119 213 (accept_3_4 10 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 119 213 (Polychromatic418967fa.accept_13_9_2_5_1_2310 9 119 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 119 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 119 213 (accept_3_4 7 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  119 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 119 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 5 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 119 213 (accept_3_4 4 119 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 119 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 3 119 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 119 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 119 213 (accept_3_4 1 119 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 119
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 96 118
  213 (Eq.refl Bool.true) (allA_succ_of_accept 95 118 213 (accept_3_5 95 118 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 94 118 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 94 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 118 213 (Polychromatic418967fa.accept_7_2_6_3_1_100
  93 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 118 213 (accept_3_5 92
  118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 118 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 91 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 90 118 213 (Polychromatic418967fa.accept_12_6_10_9_1_531 90 118 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 118 213 (accept_3_5 89 118 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 118 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 88 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 118 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 87
  118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 118 213 (accept_3_5 86
  118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 118 213
  (Polychromatic418967fa.accept_6_1_4_3_1_14 85 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 118 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 84 118 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 118 213 (accept_3_5 83 118 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 118 213 (Polychromatic418967fa.accept_13_4_1_5_1_1628 82 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 118 213
  (Polychromatic418967fa.accept_7_4_6_3_1_271 81 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 118 213 (accept_3_5 80 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 118 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 118 213 (Polychromatic418967fa.accept_11_1_8_4_1_717 78 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 118 213 (accept_3_5 77 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 118 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 76 118 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 118 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 75 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 118 213 (accept_3_5 74 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 118 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 118 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 72 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 118 213 (accept_3_5 71 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 118 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 70 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 118 213
  (Polychromatic418967fa.accept_13_4_1_5_1_1628 69 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 118 213 (accept_3_5 68 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 118 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 118 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 66 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 118 213 (accept_3_5 65 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 118 213 (Polychromatic418967fa.accept_13_12_1_5_1_1650 64 118 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 118 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 118 213 (accept_3_5 62 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 118 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 118 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 60 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 118 213 (accept_3_5 59 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 118 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 58 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 118 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 57 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 118 213 (accept_3_5 56 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 118 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 118 213 (Polychromatic418967fa.accept_12_6_10_9_1_531 54 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 118 213 (accept_3_5 53 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 118 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 52 118 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 118 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 118 213 (accept_3_5 50 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 118 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 118 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 48 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 118 213 (accept_3_5 47 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 118 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 46 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 118 213
  (Polychromatic418967fa.accept_10_5_8_3_1_229 45 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 118 213 (accept_3_5 44 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 118 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 118 213 (Polychromatic418967fa.accept_12_6_10_9_1_531 42 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 118 213 (accept_3_5 41 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 118 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 40 118 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 118 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 118 213 (accept_3_5 38 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 118 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 118 213 (Polychromatic418967fa.accept_10_6_8_3_1_930 36 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 118 213 (accept_3_5 35 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 118 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 34 118 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 118 213
  (Polychromatic418967fa.accept_16_1_6_5_1_4385 33 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 118 213 (accept_3_5 32 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 118 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 118 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 30 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 118 213 (accept_3_5 29 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 118 213 (Polychromatic418967fa.accept_20_8_18_13_1_8326 28 118 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 118 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 118 213 (accept_3_5 26 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 118 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 118 213 (Polychromatic418967fa.accept_14_10_6_3_1_1055 24 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 118 213 (accept_3_5 23 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 118 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 22 118 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 118 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 21 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 118 213 (accept_3_5 20 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 118 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 118 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 18 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 118 213 (accept_3_5 17 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 118 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 16 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 118 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 118 213 (accept_3_5 14 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 118 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 118 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 12 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 118 213 (accept_3_5 11 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 118 213 (Polychromatic418967fa.accept_14_10_6_3_1_1055 10 118 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 118 213
  (Polychromatic418967fa.accept_7_2_6_3_1_100 9 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 118 213 (accept_3_5 8 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  118 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 118 213 (Polychromatic418967fa.accept_10_6_8_3_1_930 6 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 118 213 (accept_3_5 5 118 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 118 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 4 118 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 118 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 3 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 118 213 (accept_3_5 2 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  118 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 118 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 118
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 97 117
  213 (Eq.refl Bool.true) (allA_succ_of_gcd 96 117 213 3 32 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 117 213 (Polychromatic418967fa.accept_10_5_7_3_1_561 95 117 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 117 213
  (Polychromatic418967fa.accept_10_4_7_3_1_54 94 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 93 117 213 3 31 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 92 117 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 92 117 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 117 213 (Polychromatic418967fa.accept_11_3_7_4_1_1133
  91 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 117 213 3 30 39 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 117 213
  (Polychromatic418967fa.accept_18_17_9_15_1_7268 89 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 117 213 (Polychromatic418967fa.accept_15_13_12_3_1_1180 88 117 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 117 213 3 29 39 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 117 213
  (Polychromatic418967fa.accept_7_2_5_3_1_98 86 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 117 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 85 117 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 117 213 3 28 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 117 213 (Polychromatic418967fa.accept_15_8_12_3_1_1912
  83 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 117 213
  (Polychromatic418967fa.accept_14_12_5_3_1_1011 82 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 117 213 3 27 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 117 213 (Polychromatic418967fa.accept_11_3_7_4_1_1133 80 117 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 117 213
  (Polychromatic418967fa.accept_7_2_5_3_1_98 79 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 117 213 3 26 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 117 213 (Polychromatic418967fa.accept_15_2_12_3_1_1183 77 117 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 117 213
  (Polychromatic418967fa.accept_10_6_7_3_1_547 76 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 117 213 3 25 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 117 213 (Polychromatic418967fa.accept_10_4_7_3_1_54 74 117 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 117 213
  (Polychromatic418967fa.accept_15_13_12_3_1_1180 73 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 72 117 213 3 24 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 71 117 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 71 117 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 117 213
  (Polychromatic418967fa.accept_18_16_9_15_1_4614 70 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 69 117 213 3 23 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 68 117 213 (Polychromatic418967fa.accept_14_12_5_3_1_1011 68 117 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 117 213
  (Polychromatic418967fa.accept_15_7_12_3_1_1137 67 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 117 213 3 22 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 117 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 65 117 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 117 213 (Polychromatic418967fa.accept_7_1_5_3_1_268
  64 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 117 213 3 21 39 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 117 213
  (Polychromatic418967fa.accept_15_2_12_3_1_1183 62 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 117 213 (Polychromatic418967fa.accept_27_7_9_24_1_12599 61 117 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 117 213 3 20 39 71 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 117 213
  (Polychromatic418967fa.accept_18_5_9_15_1_4695 59 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 117 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 58 117 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 117 213 3 19 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 117 213 (Polychromatic418967fa.accept_10_6_7_3_1_547
  56 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 117 213
  (Polychromatic418967fa.accept_10_5_7_3_1_561 55 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 117 213 3 18 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 117 213 (Polychromatic418967fa.accept_15_8_12_3_1_1912 53 117 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 117 213
  (Polychromatic418967fa.accept_11_8_7_4_1_3011 52 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 117 213 3 17 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 117 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 50 117 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 117 213
  (Polychromatic418967fa.accept_19_11_3_4_1_4242 49 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 117 213 3 16 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 117 213 (Polychromatic418967fa.accept_11_3_7_4_1_1133 47 117 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 117 213
  (Polychromatic418967fa.accept_10_6_7_3_1_547 46 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 117 213 3 15 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 117 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 44 117 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 117 213 (Polychromatic418967fa.accept_7_1_5_3_1_268
  43 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 117 213 3 14 39 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 117 213
  (Polychromatic418967fa.accept_11_8_7_4_1_3011 41 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 117 213 (Polychromatic418967fa.accept_14_12_5_3_1_1011 40 117 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 117 213 3 13 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 117 213 (Polychromatic418967fa.accept_15_8_12_3_1_1912
  38 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 117 213
  (Polychromatic418967fa.accept_7_2_5_3_1_98 37 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 117 213 3 12 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 117 213 (Polychromatic418967fa.accept_10_5_7_3_1_561 35 117 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 117 213 (Polychromatic418967fa.accept_10_4_7_3_1_54
  34 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 117 213 3 11 39 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 117 213
  (Polychromatic418967fa.accept_15_2_12_3_1_1183 32 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 117 213 (Polychromatic418967fa.accept_21_10_12_3_1_8076 31 117 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 117 213 3 10 39 71 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 117 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 29 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 117 213 (Polychromatic418967fa.accept_15_13_12_3_1_1180 28 117 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 117 213 3 9 39 71 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 117 213
  (Polychromatic418967fa.accept_10_6_7_3_1_547 26 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 117 213 (Polychromatic418967fa.accept_10_5_7_3_1_561 25 117 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 117 213 3 8 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 117 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 23
  117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 117 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 22 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 117 213 3 7 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 117 213 (Polychromatic418967fa.accept_19_1_3_4_1_4306 20 117 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 117 213 (Polychromatic418967fa.accept_11_8_7_4_1_3011 19 117
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 117 213 3 6 39 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 117 213
  (Polychromatic418967fa.accept_15_2_12_3_1_1183 17 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 117 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 16 117 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 117 213 3 5 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 117 213 (Polychromatic418967fa.accept_10_4_7_3_1_54 14
  117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 117 213
  (Polychromatic418967fa.accept_15_13_12_3_1_1180 13 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 117 213 3 4 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 117 213 (Polychromatic418967fa.accept_18_11_9_15_1_5988 11 117 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 117 213
  (Polychromatic418967fa.accept_18_10_9_15_1_7267 10 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 9 117 213 3 3 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 8 117 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 8 117 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 117 213 (Polychromatic418967fa.accept_15_7_12_3_1_1137
  7 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 117 213 3 2 39 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 117 213
  (Polychromatic418967fa.accept_10_5_7_3_1_561 5 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 117 213 (Polychromatic418967fa.accept_10_4_7_3_1_54 4 117 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 117 213 3 1 39 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 117 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 2 117 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 117 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 1 117 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 117 213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 98 116 213 (Eq.refl Bool.true) (allA_succ_of_accept 97 116 213 (accept_3_4 97 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 116 213 (Polychromatic418967fa.accept_15_6_11_3_1_1172 96 116 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 95 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 116 213 (accept_3_4 94 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 116 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 93 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 116 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 92 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 116 213 (accept_3_4 91 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 116 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 90 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 89 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 116 213 (accept_3_4 88 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 116 213 (Polychromatic418967fa.accept_10_7_6_3_1_927 87 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 116 213 (Polychromatic418967fa.accept_9_5_8_6_1_281 86 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 116 213 (accept_3_4 85 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 116 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 84 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 83 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 116 213 (accept_3_4 82 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 116 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 81 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 116 213 (Polychromatic418967fa.accept_13_2_12_5_1_1602 80 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 116 213 (accept_3_4 79 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 116 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 78 116 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 77 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 116 213 (accept_3_4 76 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 116 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 75 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 116 213 (Polychromatic418967fa.accept_9_2_8_6_1_79 74 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 116 213 (accept_3_4 73 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 116 213 (Polychromatic418967fa.accept_13_7_12_5_1_1603 72 116 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 71 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 116 213 (accept_3_4 70 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 116 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 69 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 116 213 (Polychromatic418967fa.accept_9_5_8_6_1_281 68 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 116 213 (accept_3_4 67 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 116 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 66 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 65 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 116 213 (accept_3_4 64 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 116 213 (Polychromatic418967fa.accept_14_7_4_3_1_488 63 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 116 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 62 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 116 213 (accept_3_4 61 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 116 213 (Polychromatic418967fa.accept_13_8_12_5_1_1604 60 116 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 59 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 116 213 (accept_3_4 58 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 116 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 57 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 116 213 (Polychromatic418967fa.accept_9_2_8_6_1_79 56 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 116 213 (accept_3_4 55 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 116 213 (Polychromatic418967fa.accept_12_6_8_9_1_553 54 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 53 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 116 213 (accept_3_4 52 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 116 213 (Polychromatic418967fa.accept_15_6_11_3_1_1172 51 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 116 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 50 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 116 213 (accept_3_4 49 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 116 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 48 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 47 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 116 213 (accept_3_4 46 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 116 213 (Polychromatic418967fa.accept_13_6_12_5_1_2304 45 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 116 213 (Polychromatic418967fa.accept_15_14_11_3_1_1957 44 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 116 213 (accept_3_4 43 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 116 213 (Polychromatic418967fa.accept_12_6_8_9_1_553 42 116
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 41 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 116 213 (accept_3_4 40 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 116 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 39 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 116 213 (Polychromatic418967fa.accept_9_2_8_6_1_79 38 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 116 213 (accept_3_4 37 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 116 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 36 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 35 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 116 213 (accept_3_4 34 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 116 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 33 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 116 213 (Polychromatic418967fa.accept_9_5_8_6_1_281 32 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 116 213 (accept_3_4 31 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 116 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 30 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 29 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 116 213 (accept_3_4 28 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 116 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 27 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 116 213 (Polychromatic418967fa.accept_19_7_2_4_1_12590 26 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 116 213 (accept_3_4 25 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 116 213 (Polychromatic418967fa.accept_11_2_6_4_1_3028 24 116
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 23 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 116 213 (accept_3_4 22 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 116 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 21 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 116 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 20 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 116 213 (accept_3_4 19 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 116 213 (Polychromatic418967fa.accept_10_8_6_3_1_1394 18 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 17 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 116 213 (accept_3_4 16 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 116 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 15 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 116 213 (Polychromatic418967fa.accept_9_5_8_6_1_281 14 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 116 213 (accept_3_4 13 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 116 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 12 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 11 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 116 213 (accept_3_4 10 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  116 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 9 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 116 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 8 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 116 213 (accept_3_4 7 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 116 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 6 116 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 116 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 5 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 116 213 (accept_3_4 4 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  116 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 3 116 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 116 213 (Polychromatic418967fa.accept_9_2_8_6_1_79 2 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 116 213 (accept_3_4 1 116 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 116
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 99
  115 213 (Eq.refl Bool.true) (allA_succ_of_accept 98 115 213 (accept_3_5 98 115 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 97 115 213 (Polychromatic418967fa.accept_10_7_5_3_1_542 97 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 115 213
  (Polychromatic418967fa.accept_15_6_10_3_1_2844 96 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 115 213 (accept_3_5 95 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 115 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 115 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 93 115 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 115 213 (accept_3_5 92 115 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 115 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 91 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 115 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 90 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 115 213 (accept_3_5 89 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 115 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 88 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 115 213 (Polychromatic418967fa.accept_10_7_5_3_1_542 87 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 115 213 (accept_3_5 86 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 115 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 85 115 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 115 213
  (Polychromatic418967fa.accept_9_3_7_6_1_76 84 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 115 213 (accept_3_5 83 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 115 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 115 213 (Polychromatic418967fa.accept_13_3_11_5_1_2348 81 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 115 213 (accept_3_5 80 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 115 213 (Polychromatic418967fa.accept_19_3_1_4_1_1860 79 115
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 115 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 78 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 115 213 (accept_3_5 77 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 115 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 115 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 75 115 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 115 213 (accept_3_5 74 115 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 115 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 73 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 115 213
  (Polychromatic418967fa.accept_10_2_5_3_1_1408 72 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 115 213 (accept_3_5 71 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 115 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 115 213 (Polychromatic418967fa.accept_15_9_10_3_1_2845 69 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 115 213 (accept_3_5 68 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 115 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 67 115 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 115 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 66 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 115 213 (accept_3_5 65 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 115 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 115 213 (Polychromatic418967fa.accept_12_3_7_9_1_1009 63 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 115 213 (accept_3_5 62 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 115 213 (Polychromatic418967fa.accept_17_10_13_9_1_3913 61 115
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 115 213
  (Polychromatic418967fa.accept_19_3_1_4_1_1860 60 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 115 213 (accept_3_5 59 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 115 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 115 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 57 115 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 115 213 (accept_3_5 56 115 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 115 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 55 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 115 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 54 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 115 213 (accept_3_5 53 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 115 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 115 213 (Polychromatic418967fa.accept_12_3_7_9_1_1009 51 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 115 213 (accept_3_5 50 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 115 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 49 115 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 115 213
  (Polychromatic418967fa.accept_9_3_7_6_1_76 48 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 115 213 (accept_3_5 47 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 115 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 115 213 (Polychromatic418967fa.accept_13_6_11_5_1_133 45 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 115 213 (accept_3_5 44 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 115 213 (Polychromatic418967fa.accept_11_10_5_4_1_711 43 115
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 115 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 42 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 115 213 (accept_3_5 41 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 115 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 115 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 39 115 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 115 213 (accept_3_5 38 115 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 115 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 37 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 115 213
  (Polychromatic418967fa.accept_15_6_10_3_1_2844 36 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 115 213 (accept_3_5 35 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 115 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 115 213 (Polychromatic418967fa.accept_13_7_11_5_1_2302 33 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 115 213 (accept_3_5 32 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 115 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 31 115 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 115 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 30 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 115 213 (accept_3_5 29 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 115 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 115 213 (Polychromatic418967fa.accept_10_7_5_3_1_542 27 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 115 213 (accept_3_5 26 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 115 213 (Polychromatic418967fa.accept_20_5_15_13_1_5235 25 115
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 115 213
  (Polychromatic418967fa.accept_15_9_10_3_1_2845 24 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 115 213 (accept_3_5 23 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 115 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 115 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 21 115 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 115 213 (accept_3_5 20 115 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 115 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 19 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 115 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 115 213 (accept_3_5 17 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 115 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 115 213 (Polychromatic418967fa.accept_12_3_7_9_1_1009 15 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 115 213 (accept_3_5 14 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 115 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 13 115 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 115 213
  (Polychromatic418967fa.accept_9_3_7_6_1_76 12 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 115 213 (accept_3_5 11 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 115 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 115 213 (Polychromatic418967fa.accept_15_9_10_3_1_2845 9 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 115 213 (accept_3_5 8 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 115 213 (Polychromatic418967fa.accept_10_7_5_3_1_542 7 115 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 115 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 115 213 (accept_3_5 5 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  115 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 115 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 115 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 3 115 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 115 213 (accept_3_5 2 115 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 115 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 1 115 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 115
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 100
  114 213 (Eq.refl Bool.true) (allA_succ_of_gcd 99 114 213 3 33 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 114 213 (Polychromatic418967fa.accept_12_2_6_9_1_19 98 114 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 114 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 97 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 114 213 3 32 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 114 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 95 114 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 114 213 (Polychromatic418967fa.accept_12_10_6_9_1_549
  94 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 114 213 3 31 38 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 114 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 92 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 114 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 91 114 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 114 213 3 30 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 114 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 89
  114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 114 213
  (Polychromatic418967fa.accept_12_4_6_9_1_548 88 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 114 213 3 29 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 114 213 (Polychromatic418967fa.accept_12_2_6_9_1_19 86 114 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 114 213 (Polychromatic418967fa.accept_7_1_2_3_1_257
  85 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 114 213 3 28 38 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 114 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 83 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 114 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 82 114 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 114 213 3 27 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 114 213 (Polychromatic418967fa.accept_12_8_6_9_1_1608
  80 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 114 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 79 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 114 213 3 26 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 114 213 (Polychromatic418967fa.accept_10_7_4_3_1_560 77 114 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 114 213 (Polychromatic418967fa.accept_7_6_2_3_1_107
  76 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 114 213 3 25 38 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 114 213
  (Polychromatic418967fa.accept_12_2_6_9_1_19 74 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 114 213 (Polychromatic418967fa.accept_13_8_10_5_1_977 73 114 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 114 213 3 24 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 114 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 71
  114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 114 213
  (Polychromatic418967fa.accept_12_10_6_9_1_549 70 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 114 213 3 23 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 114 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 68 114 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 114 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 67
  114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 114 213 3 22 38 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 114 213
  (Polychromatic418967fa.accept_15_5_9_3_1_528 65 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 114 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 64 114 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 114 213 3 21 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 114 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 62
  114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 114 213
  (Polychromatic418967fa.accept_7_5_2_3_1_106 61 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 114 213 3 20 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 114 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 114 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 114 213 (Polychromatic418967fa.accept_12_10_6_9_1_549
  58 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 114 213 3 19 38 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 114 213
  (Polychromatic418967fa.accept_12_8_6_9_1_1608 56 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 114 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 114 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 114 213 3 18 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 114 213 (Polychromatic418967fa.accept_15_8_9_3_1_1194
  53 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 114 213
  (Polychromatic418967fa.accept_12_4_6_9_1_548 52 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 114 213 3 17 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 114 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 50 114 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 114 213 (Polychromatic418967fa.accept_10_9_4_3_1_539
  49 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 114 213 3 16 38 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 114 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 114 213 (Polychromatic418967fa.accept_12_10_6_9_1_549 46 114 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 114 213 3 15 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 114 213 (Polychromatic418967fa.accept_12_8_6_9_1_1608
  44 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 114 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 43 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 114 213 3 14 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 114 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 41 114 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 114 213 (Polychromatic418967fa.accept_7_5_2_3_1_106
  40 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 114 213 3 13 38 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 114 213
  (Polychromatic418967fa.accept_12_2_6_9_1_19 38 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 114 213 (Polychromatic418967fa.accept_10_7_4_3_1_560 37 114 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 114 213 3 12 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 114 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 35
  114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 114 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 34 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 114 213 3 11 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 114 213 (Polychromatic418967fa.accept_12_8_6_9_1_1608 32 114 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 114 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 31 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 114 213 3 10 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 114 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 29 114 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 114 213 (Polychromatic418967fa.accept_12_4_6_9_1_548
  28 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 114 213 3 9 38 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 114 213
  (Polychromatic418967fa.accept_7_5_2_3_1_106 26 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 114 213 (Polychromatic418967fa.accept_15_10_9_3_1_1947 25 114 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 114 213 3 8 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 114 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 23
  114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 114 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 22 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 114 213 3 7 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 114 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 20 114 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 114 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 114 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 114 213 3 6 38 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 114 213
  (Polychromatic418967fa.accept_10_7_4_3_1_560 17 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 114 213 (Polychromatic418967fa.accept_12_4_6_9_1_548 16 114 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 114 213 3 5 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 114 213 (Polychromatic418967fa.accept_12_2_6_9_1_19 14
  114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 114 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 13 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 114 213 3 4 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 114 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 114 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 114 213 (Polychromatic418967fa.accept_12_10_6_9_1_549 10 114
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 114 213 3 3 38 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 114 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 8 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 114 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 114 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 114 213 3 2 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 114 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 5 114 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 114 213
  (Polychromatic418967fa.accept_12_4_6_9_1_548 4 114 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 114 213 3 1 38 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 114 213 (Polychromatic418967fa.accept_12_2_6_9_1_19 2 114 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 114 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 1 114 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 114
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  101 113 213 (Eq.refl Bool.true) (allA_succ_of_accept 100 113 213 (accept_3_4 100 113 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 113 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 99 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 98 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 113 213 (accept_3_4 97 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 113 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 96 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 113 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 95 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 113 213 (accept_3_4 94 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 113 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 93 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 92 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 113 213 (accept_3_4 91 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 113 213 (Polychromatic418967fa.accept_19_14_18_4_1_4275 90 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 113 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 89 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 113 213 (accept_3_4 88 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 113 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 87 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 86 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 113 213 (accept_3_4 85 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 113 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 84 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 113 213 (Polychromatic418967fa.accept_9_2_5_6_1_536 83 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 113 213 (accept_3_4 82 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 113 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 81 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 80 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 113 213 (accept_3_4 79 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 113 213 (Polychromatic418967fa.accept_18_6_5_15_1_7292 78 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 113 213 (Polychromatic418967fa.accept_16_13_1_5_1_5469 77 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 113 213 (accept_3_4 76 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 113 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 75 113 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 74 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 113 213 (accept_3_4 73 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 113 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 72 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 113 213 (Polychromatic418967fa.accept_9_8_5_6_1_538 71 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 113 213 (accept_3_4 70 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 113 213 (Polychromatic418967fa.accept_13_4_9_5_1_1641 69 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 68 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 113 213 (accept_3_4 67 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 113 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 66 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 113 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 65 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 113 213 (accept_3_4 64 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 113 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 63 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 62 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 113 213 (accept_3_4 61 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 113 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 60 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 113 213 (Polychromatic418967fa.accept_17_8_11_9_1_5099 59 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 113 213 (accept_3_4 58 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 113 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 57 113 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 56 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 113 213 (accept_3_4 55 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 113 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 54 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 113 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 53 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 113 213 (accept_3_4 52 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 113 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 51 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 50 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 113 213 (accept_3_4 49 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 113 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 48 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 113 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 47 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 113 213 (accept_3_4 46 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 113 213 (Polychromatic418967fa.accept_16_13_1_5_1_5469 45 113 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 113 213 (accept_3_4 43 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 113 213 (Polychromatic418967fa.accept_13_3_9_5_1_2340 42 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 113 213 (Polychromatic418967fa.accept_13_2_9_5_1_959 41 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 113 213 (accept_3_4 40 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 113 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 39 113 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 38 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 113 213 (accept_3_4 37 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 113 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 36 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 113 213 (Polychromatic418967fa.accept_9_8_5_6_1_538 35 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 113 213 (accept_3_4 34 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 113 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 33 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 113 213 (accept_3_4 31 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 113 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 30 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 113 213 (Polychromatic418967fa.accept_9_2_5_6_1_536 29 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 113 213 (accept_3_4 28 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 113 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 27 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 26 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 113 213 (accept_3_4 25 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 113 213 (Polychromatic418967fa.accept_15_9_8_3_1_557 24 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 113 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 23 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 113 213 (accept_3_4 22 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 113 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 21 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 113 213 (accept_3_4 19 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 113 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 18 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 113 213 (Polychromatic418967fa.accept_9_8_5_6_1_538 17 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 113 213 (accept_3_4 16 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 113 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 15 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 14 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 113 213 (accept_3_4 13 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 113 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 12 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 113 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 11 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 113 213 (accept_3_4 10 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 113 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 9 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 113 213 (accept_3_4 7 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  113 213 (Polychromatic418967fa.accept_16_6_1_5_1_2242 6 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 113 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 5 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 113 213 (accept_3_4 4 113 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 113 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 3 113 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 113 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 2 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 113 213 (accept_3_4 1 113 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 113
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  102 112 213 (Eq.refl Bool.true) (allA_succ_of_accept 101 112 213 (accept_3_5 101 112 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 112 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 100 112 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 112 213 (Polychromatic418967fa.accept_18_9_4_15_1_555
  99 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 112 213 (accept_3_5 98
  112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 112 213
  (Polychromatic418967fa.accept_6_1_4_3_1_14 97 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 96 112 213 (Polychromatic418967fa.accept_18_6_4_15_1_2276 96 112 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 112 213 (accept_3_5 95 112 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 94 112 213 (Polychromatic418967fa.accept_11_6_2_4_1_1703 94 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 112 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 93 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 112 213 (accept_3_5 92 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 91 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 112 213 (Polychromatic418967fa.accept_12_6_4_9_1_544 90 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 112 213 (accept_3_5 89 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 112 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 88 112 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 112 213
  (Polychromatic418967fa.accept_15_12_7_3_1_1940 87 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 112 213 (accept_3_5 86 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 85 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 112 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 84 112 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 112 213 (accept_3_5 83 112 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 112 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 82 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 112 213
  (Polychromatic418967fa.accept_10_1_2_3_1_1910 81 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 112 213 (accept_3_5 80 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 79 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 112 213 (Polychromatic418967fa.accept_12_6_4_9_1_544 78 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 112 213 (accept_3_5 77 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 112 213 (Polychromatic418967fa.accept_24_4_16_21_1_12598 76
  112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 112 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 75 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 112 213 (accept_3_5 74 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 112 213 (Polychromatic418967fa.accept_11_6_2_4_1_1703 72 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 112 213 (accept_3_5 71 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 112 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 70 112 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 112 213
  (Polychromatic418967fa.accept_17_1_10_9_1_3884 69 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 112 213 (accept_3_5 68 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 112 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 66 112 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 112 213 (accept_3_5 65 112 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 112 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 64 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 112 213
  (Polychromatic418967fa.accept_18_9_4_15_1_555 63 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 112 213 (accept_3_5 62 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 112 213 (Polychromatic418967fa.accept_18_6_4_15_1_2276 60 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 112 213 (accept_3_5 59 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 112 213 (Polychromatic418967fa.accept_19_1_17_4_1_8520 58 112
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 112 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 57 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 112 213 (accept_3_5 56 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 112 213 (Polychromatic418967fa.accept_12_6_4_9_1_544 54 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 112 213 (accept_3_5 53 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 112 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 52 112 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 112 213
  (Polychromatic418967fa.accept_10_1_2_3_1_1910 51 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 112 213 (accept_3_5 50 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 112 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 48 112 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 112 213 (accept_3_5 47 112 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 112 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 46 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 112 213
  (Polychromatic418967fa.accept_10_5_2_3_1_239 45 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 112 213 (accept_3_5 44 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 112 213 (Polychromatic418967fa.accept_11_9_2_4_1_707 42 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 112 213 (accept_3_5 41 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 112 213 (Polychromatic418967fa.accept_13_1_8_5_1_2315 40 112
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 112 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 39 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 112 213 (accept_3_5 38 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 112 213 (Polychromatic418967fa.accept_13_10_8_5_1_1616 36 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 112 213 (accept_3_5 35 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 112 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 34 112 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 112 213
  (Polychromatic418967fa.accept_17_16_10_9_1_11361 33 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 112 213 (accept_3_5 32 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 112 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 112 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 30 112 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 112 213 (accept_3_5 29 112 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 112 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 28
  112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 112 213
  (Polychromatic418967fa.accept_13_1_8_5_1_2315 27 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 112 213 (accept_3_5 26 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 112 213 (Polychromatic418967fa.accept_18_6_4_15_1_2276 24 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 112 213 (accept_3_5 23 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 112 213 (Polychromatic418967fa.accept_21_1_7_3_1_6450 22 112
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 112 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 21 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 112 213 (accept_3_5 20 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 112 213 (Polychromatic418967fa.accept_12_6_4_9_1_544 18 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 112 213 (accept_3_5 17 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 112 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 16 112 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 112 213
  (Polychromatic418967fa.accept_10_5_2_3_1_239 15 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 112 213 (accept_3_5 14 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 112 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 12 112 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 112 213 (accept_3_5 11 112 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 112 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 10 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 112 213
  (Polychromatic418967fa.accept_11_9_2_4_1_707 9 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 112 213 (accept_3_5 8 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 112 213 (Polychromatic418967fa.accept_11_6_2_4_1_1703 6 112 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 112 213 (accept_3_5 5 112 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 112 213 (Polychromatic418967fa.accept_15_4_7_3_1_119 4 112 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 112 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 3 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 112 213 (accept_3_5 2 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  112 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 112 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 112
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  103 111 213 (Eq.refl Bool.true) (allA_succ_of_gcd 102 111 213 3 34 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 111 213 (Polychromatic418967fa.accept_9_2_3_6_1_88
  101 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 111 213
  (Polychromatic418967fa.accept_7_2_6_3_1_100 100 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 99 111 213 3 33 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 98 111 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 98 111 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 111 213 (Polychromatic418967fa.accept_9_7_3_6_1_270
  97 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 111 213 3 32 37 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 111 213
  (Polychromatic418967fa.accept_7_4_6_3_1_271 95 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 111 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 111 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 111 213 3 31 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 111 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 92
  111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 111 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 91 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 111 213 3 30 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 111 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 89 111 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 111 213 (Polychromatic418967fa.accept_7_4_6_3_1_271
  88 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 111 213 3 29 37 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 111 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 86 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 111 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 85 111 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 111 213 3 28 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 111 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 83
  111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 111 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 82 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 111 213 3 27 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 111 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 80 111 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 111 213 (Polychromatic418967fa.accept_7_2_6_3_1_100
  79 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 111 213 3 26 37 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 111 213
  (Polychromatic418967fa.accept_9_5_3_6_1_269 77 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 111 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 76 111 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 111 213 3 25 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 111 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 74
  111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 111 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 73 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 111 213 3 24 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 111 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 71 111 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 111 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 70
  111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 111 213 3 23 37 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 111 213
  (Polychromatic418967fa.accept_9_5_3_6_1_269 68 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 111 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 67 111 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 111 213 3 22 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 111 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 65
  111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 111 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 64 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 111 213 3 21 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 111 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 111 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 111 213 (Polychromatic418967fa.accept_9_7_3_6_1_270
  61 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 111 213 3 20 37 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 111 213
  (Polychromatic418967fa.accept_9_5_3_6_1_269 59 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 111 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 111 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 111 213 3 19 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 111 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 56
  111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 111 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 55 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 111 213 3 18 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 111 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 53 111 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 111 213 (Polychromatic418967fa.accept_9_7_3_6_1_270
  52 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 111 213 3 17 37 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 111 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 111 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 49 111 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 111 213 3 16 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 111 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 47
  111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 111 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 46 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 111 213 3 15 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 111 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 44 111 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 111 213 (Polychromatic418967fa.accept_9_7_3_6_1_270
  43 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 111 213 3 14 37 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 111 213
  (Polychromatic418967fa.accept_9_5_3_6_1_269 41 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 111 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 40 111 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 111 213 3 13 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 111 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 38
  111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 111 213
  (Polychromatic418967fa.accept_7_2_6_3_1_100 37 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 111 213 3 12 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 111 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 35 111 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 111 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 34
  111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 111 213 3 11 37 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 111 213
  (Polychromatic418967fa.accept_7_4_6_3_1_271 32 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 111 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 31 111 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 111 213 3 10 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 111 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 29
  111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 111 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 28 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 111 213 3 9 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 111 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 111 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 111 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 25 111 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 111 213 3 8 37 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 111 213
  (Polychromatic418967fa.accept_7_2_6_3_1_100 23 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 111 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 111 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 111 213 3 7 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 111 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 20
  111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 111 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 19 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 111 213 3 6 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 111 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 17 111 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 111 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 16 111 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 111 213 3 5 37 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 111 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 111 213 (Polychromatic418967fa.accept_9_4_3_6_1_532 13 111 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 111 213 3 4 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 111 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 11
  111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 111 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 10 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 111 213 3 3 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 111 213 (Polychromatic418967fa.accept_9_8_3_6_1_533 8 111 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 111 213 (Polychromatic418967fa.accept_9_7_3_6_1_270 7 111 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 111 213 3 2 37 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 111 213
  (Polychromatic418967fa.accept_9_5_3_6_1_269 5 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 111 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 4 111 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 111 213 3 1 37 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 111 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 111 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 111 213
  (Polychromatic418967fa.accept_9_1_3_6_1_70 1 111 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 111
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  104 110 213 (Eq.refl Bool.true) (allA_succ_of_accept 103 110 213 (accept_3_4 103 110 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 110 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 102 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 110 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 101 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 110 213 (accept_3_4 100 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 110 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 110 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 98 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 110 213 (accept_3_4 97 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 110 213 (Polychromatic418967fa.accept_15_6_5_3_1_1988 96 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 110 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 95 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 110 213 (accept_3_4 94 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 110 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 93 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 110 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 92 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 110 213 (accept_3_4 91 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 110 213 (Polychromatic418967fa.accept_12_6_2_9_1_537 90 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 110 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 89 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 110 213 (accept_3_4 88 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 110 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 110 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 86 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 110 213 (accept_3_4 85 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 110 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 84 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 110 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 83 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 110 213 (accept_3_4 82 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 110 213 (Polychromatic418967fa.accept_13_3_6_5_1_2336 81 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 110 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 80 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 110 213 (accept_3_4 79 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 110 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 78 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 110 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 77 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 110 213 (accept_3_4 76 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 110 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 110 213 (Polychromatic418967fa.accept_16_10_14_5_1_5496 74 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 110 213 (accept_3_4 73 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 110 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 72 110 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 110 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 71 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 110 213 (accept_3_4 70 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 110 213 (Polychromatic418967fa.accept_13_4_6_5_1_2333 69 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 110 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 68 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 110 213 (accept_3_4 67 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 110 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 66 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 110 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 65 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 110 213 (accept_3_4 64 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 110 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 110 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 62 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 110 213 (accept_3_4 61 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 110 213 (Polychromatic418967fa.accept_21_18_5_3_1_11165 60 110 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 110 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 110 213 (accept_3_4 58 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 110 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 57 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 110 213 (Polychromatic418967fa.accept_13_4_6_5_1_2333 56 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 110 213 (accept_3_4 55 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 110 213 (Polychromatic418967fa.accept_12_6_2_9_1_537 54 110
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 110 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 53 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 110 213 (accept_3_4 52 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 110 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 110 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 50 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 110 213 (accept_3_4 49 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 110 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 48 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 110 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 110 213 (accept_3_4 46 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 110 213 (Polychromatic418967fa.accept_17_11_8_9_1_8919 45 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 110 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 44 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 110 213 (accept_3_4 43 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 110 213 (Polychromatic418967fa.accept_12_6_2_9_1_537 42 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 110 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 41 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 110 213 (accept_3_4 40 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 110 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 110 213 (Polychromatic418967fa.accept_13_12_6_5_1_2335 38 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 110 213 (accept_3_4 37 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 110 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 36 110 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 110 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 110 213 (accept_3_4 34 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 110 213 (Polychromatic418967fa.accept_14_5_12_3_1_3397 33 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 110 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 32 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 110 213 (accept_3_4 31 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 110 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 30 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 110 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 29 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 110 213 (accept_3_4 28 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 110 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 110 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 26 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 110 213 (accept_3_4 25 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 110 213 (Polychromatic418967fa.accept_13_11_6_5_1_2339 24 110 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 110 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 110 213 (accept_3_4 22 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 110 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 21 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 110 213 (Polychromatic418967fa.accept_19_1_15_4_1_4311 20 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 110 213 (accept_3_4 19 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 110 213 (Polychromatic418967fa.accept_12_6_2_9_1_537 18 110
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 110 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 17 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 110 213 (accept_3_4 16 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 110 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 110 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 14 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 110 213 (accept_3_4 13 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 110 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 12 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 110 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 11 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 110 213 (accept_3_4 10 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  110 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 9 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 110 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 8 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 110 213 (accept_3_4 7 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 110 213 (Polychromatic418967fa.accept_12_6_2_9_1_537 6 110 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 110 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 5 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 110 213 (accept_3_4 4 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  110 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 110 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 110 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 2 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 110 213 (accept_3_4 1 110 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 110
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 105 109 213 (Eq.refl Bool.true) (allA_succ_of_accept 104 109 213 (accept_3_5 104 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 109 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 103 109
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 109 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 102 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 109 213 (accept_3_5 101 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 100 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 109 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 99 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 109 213 (accept_3_5 98 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 97 109 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 97 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 109 213
  (Polychromatic418967fa.accept_10_6_9_3_1_935 96 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 109 213 (accept_3_5 95 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 94 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 109 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 93 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 109 213 (accept_3_5 92 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 109 213 (Polychromatic418967fa.accept_14_7_11_3_1_5365 91 109 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 109 213
  (Polychromatic418967fa.accept_7_6_4_3_1_266 90 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 109 213 (accept_3_5 89 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 88 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 109 213 (Polychromatic418967fa.accept_12_3_1_9_1_202 87 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 109 213 (accept_3_5 86 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 109 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 85 109 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 109 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 84 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 109 213 (accept_3_5 83 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 82 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 109 213 (Polychromatic418967fa.accept_16_1_13_5_1_2280 81 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 109 213 (accept_3_5 80 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 109 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 79 109 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 109 213
  (Polychromatic418967fa.accept_7_1_4_3_1_21 78 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 109 213 (accept_3_5 77 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 109 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 75 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 109 213 (accept_3_5 74 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 109 213 (Polychromatic418967fa.accept_16_9_13_5_1_2238 73 109 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 109 213
  (Polychromatic418967fa.accept_16_8_13_5_1_1395 72 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 109 213 (accept_3_5 71 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 70 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 109 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 69 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 109 213 (accept_3_5 68 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 109 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 67 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 109 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 66 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 109 213 (accept_3_5 65 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 109 213 (Polychromatic418967fa.accept_12_3_1_9_1_202 63 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 109 213 (accept_3_5 62 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 109 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 61 109 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 109 213
  (Polychromatic418967fa.accept_11_5_10_4_1_1157 60 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 109 213 (accept_3_5 59 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 58 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 109 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 57 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 109 213 (accept_3_5 56 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 109 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 55 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 109 213
  (Polychromatic418967fa.accept_10_4_9_3_1_1907 54 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 109 213 (accept_3_5 53 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 109 213 (Polychromatic418967fa.accept_12_3_1_9_1_202 51 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 109 213 (accept_3_5 50 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 109 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 49 109 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 109 213
  (Polychromatic418967fa.accept_7_6_4_3_1_266 48 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 109 213 (accept_3_5 47 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 109 213 (Polychromatic418967fa.accept_19_7_14_4_1_4268 45 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 109 213 (accept_3_5 44 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 109 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 43 109 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 109 213
  (Polychromatic418967fa.accept_16_10_13_5_1_3292 42 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 109 213 (accept_3_5 41 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 109 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 109 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 39 109 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 109 213 (accept_3_5 38 109 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 109 213 (Polychromatic418967fa.accept_15_7_4_3_1_1930
  37 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 109 213
  (Polychromatic418967fa.accept_7_1_4_3_1_21 36 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 109 213 (accept_3_5 35 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 109 213 (Polychromatic418967fa.accept_16_1_13_5_1_2280 33 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 109 213 (accept_3_5 32 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 109 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 31 109 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 109 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 30 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 109 213 (accept_3_5 29 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 109 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 27 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 109 213 (accept_3_5 26 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 109 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 25 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 109 213
  (Polychromatic418967fa.accept_10_4_9_3_1_1907 24 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 109 213 (accept_3_5 23 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 109 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 21 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 109 213 (accept_3_5 20 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 109 213 (Polychromatic418967fa.accept_17_2_7_9_1_2796 19 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 109 213
  (Polychromatic418967fa.accept_16_2_13_5_1_2257 18 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 109 213 (accept_3_5 17 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 109 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 15 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 109 213 (accept_3_5 14 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 109 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 13 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 109 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 12 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 109 213 (accept_3_5 11 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 109 213 (Polychromatic418967fa.accept_16_9_13_5_1_2238 9 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 109 213 (accept_3_5 8 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 109 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 7 109 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 109 213
  (Polychromatic418967fa.accept_7_6_4_3_1_266 6 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 109 213 (accept_3_5 5 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  109 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 109 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 109 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 3 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 109 213 (accept_3_5 2 109 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 109 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 1 109 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 109
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 106 108 213 (Eq.refl Bool.true) (allA_succ_of_gcd 105 108 213 3 35 36 71 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 104 108 213
  (Polychromatic418967fa.accept_14_6_10_3_1_1038 104 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 108 213 (Polychromatic418967fa.accept_13_12_4_5_1_1637 103 108 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 108 213 3 34 36 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 108 213
  (Polychromatic418967fa.accept_10_1_8_3_1_947 101 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 108 213 (Polychromatic418967fa.accept_13_9_4_5_1_1651 100 108 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 99 108 213 3 33 36 71 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 108 213
  (Polychromatic418967fa.accept_19_3_13_4_1_9856 98 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 108 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 97 108 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 108 213 3 32 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 108 213 (Polychromatic418967fa.accept_10_5_8_3_1_229
  95 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 108 213
  (Polychromatic418967fa.accept_20_14_8_13_1_8293 94 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 93 108 213 3 31 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 92 108 213 (Polychromatic418967fa.accept_13_1_4_5_1_113 92 108 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 108 213
  (Polychromatic418967fa.accept_10_1_8_3_1_947 91 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 108 213 3 30 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 108 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 89 108 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 108 213
  (Polychromatic418967fa.accept_13_10_4_5_1_2331 88 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 108 213 3 29 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 108 213 (Polychromatic418967fa.accept_10_6_8_3_1_930 86 108 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 108 213 (Polychromatic418967fa.accept_10_5_8_3_1_229
  85 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 108 213 3 28 36 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 108 213
  (Polychromatic418967fa.accept_14_13_10_3_1_1037 83 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 108 213 (Polychromatic418967fa.accept_19_6_13_4_1_876 82 108 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 108 213 3 27 36 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 108 213
  (Polychromatic418967fa.accept_13_2_4_5_1_3152 80 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 108 213 (Polychromatic418967fa.accept_11_2_9_4_1_310 79 108 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 108 213 3 26 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 108 213 (Polychromatic418967fa.accept_13_12_4_5_1_1637
  77 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 108 213
  (Polychromatic418967fa.accept_10_6_8_3_1_930 76 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 108 213 3 25 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 108 213 (Polychromatic418967fa.accept_13_9_4_5_1_1651 74 108 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 108 213
  (Polychromatic418967fa.accept_8_1_4_5_1_48 73 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 108 213 3 24 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 108 213 (Polychromatic418967fa.accept_10_1_8_3_1_947 71 108 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 108 213
  (Polychromatic418967fa.accept_22_4_20_15_1_7892 70 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 69 108 213 3 23 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 68 108 213 (Polychromatic418967fa.accept_11_2_9_4_1_310 68 108 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 108 213
  (Polychromatic418967fa.accept_13_2_4_5_1_3152 67 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 108 213 3 22 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 108 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 65 108 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 108 213
  (Polychromatic418967fa.accept_13_12_4_5_1_1637 64 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 108 213 3 21 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 108 213 (Polychromatic418967fa.accept_13_10_4_5_1_2331 62 108 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 108 213
  (Polychromatic418967fa.accept_10_1_8_3_1_947 61 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 108 213 3 20 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 108 213 (Polychromatic418967fa.accept_17_8_6_9_1_7768 59 108 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 108 213
  (Polychromatic418967fa.accept_13_6_4_5_1_2330 58 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 108 213 3 19 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 108 213 (Polychromatic418967fa.accept_10_6_8_3_1_930 56 108 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 108 213 (Polychromatic418967fa.accept_10_5_8_3_1_229
  55 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 108 213 3 18 36 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 108 213
  (Polychromatic418967fa.accept_13_1_4_5_1_113 53 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 108 213 (Polychromatic418967fa.accept_16_4_12_5_1_2287 52 108 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 108 213 3 17 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 108 213 (Polychromatic418967fa.accept_17_16_6_9_1_7769
  50 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 108 213
  (Polychromatic418967fa.accept_8_1_4_5_1_48 49 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 108 213 3 16 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 108 213 (Polychromatic418967fa.accept_19_9_13_4_1_2982 47 108 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 108 213
  (Polychromatic418967fa.accept_10_6_8_3_1_930 46 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 108 213 3 15 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 108 213 (Polychromatic418967fa.accept_19_6_13_4_1_876 44 108 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 108 213
  (Polychromatic418967fa.accept_20_3_8_13_1_3832 43 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 108 213 3 14 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 108 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 41 108 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 108 213 (Polychromatic418967fa.accept_13_1_4_5_1_113
  40 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 108 213 3 13 36 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 108 213
  (Polychromatic418967fa.accept_13_12_4_5_1_1637 38 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 108 213 (Polychromatic418967fa.accept_17_3_6_9_1_2761 37 108 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 108 213 3 12 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 108 213 (Polychromatic418967fa.accept_10_5_8_3_1_229
  35 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 108 213
  (Polychromatic418967fa.accept_14_6_10_3_1_1038 34 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 108 213 3 11 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 108 213 (Polychromatic418967fa.accept_13_6_4_5_1_2330 32 108 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 108 213
  (Polychromatic418967fa.accept_10_1_8_3_1_947 31 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 108 213 3 10 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 108 213 (Polychromatic418967fa.accept_19_10_13_4_1_5583 29 108 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 108 213
  (Polychromatic418967fa.accept_13_2_4_5_1_3152 28 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 108 213 3 9 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 108 213 (Polychromatic418967fa.accept_10_6_8_3_1_930 26 108 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 108 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 25 108 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 108 213 3 8 36 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 108 213
  (Polychromatic418967fa.accept_13_10_4_5_1_2331 23 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 108 213 (Polychromatic418967fa.accept_13_9_4_5_1_1651 22 108 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 108 213 3 7 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 108 213 (Polychromatic418967fa.accept_14_6_10_3_1_1038
  20 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 108 213
  (Polychromatic418967fa.accept_13_6_4_5_1_2330 19 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 108 213 3 6 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 108 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 17 108 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 108 213 (Polychromatic418967fa.accept_10_6_8_3_1_930 16 108
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 108 213 3 5 36 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 108 213
  (Polychromatic418967fa.accept_13_1_4_5_1_113 14 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 108 213 (Polychromatic418967fa.accept_11_2_9_4_1_310 13 108 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 108 213 3 4 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 108 213 (Polychromatic418967fa.accept_10_1_8_3_1_947
  11 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 108 213
  (Polychromatic418967fa.accept_13_10_4_5_1_2331 10 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 108 213 3 3 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 108 213 (Polychromatic418967fa.accept_16_8_12_5_1_200 8 108 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 108 213 (Polychromatic418967fa.accept_14_7_10_3_1_1034 7 108
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 108 213 3 2 36 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 108 213
  (Polychromatic418967fa.accept_10_5_8_3_1_229 5 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 108 213 (Polychromatic418967fa.accept_16_4_12_5_1_2287 4 108 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 108 213 3 1 36 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 108 213 (Polychromatic418967fa.accept_11_2_9_4_1_310 2 108 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 108 213
  (Polychromatic418967fa.accept_8_1_4_5_1_48 1 108 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 108
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 107 213 (allA_succ_of_accept 106 107 213 (accept_3_4 106 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 105 107 213 (Polychromatic418967fa.accept_10_5_7_3_1_561 105 107 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 107 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 104 107
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 107 213 (accept_3_4 103 107
  213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 107 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 102 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 107 213 (Polychromatic418967fa.accept_9_2_8_6_1_79 101 107 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 107 213 (accept_3_4 100 107 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 107 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 99 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 107 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 98
  107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 107 213 (accept_3_4 97
  107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 107 213
  (Polychromatic418967fa.accept_7_5_2_3_1_106 96 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 107 213 (Polychromatic418967fa.accept_9_5_8_6_1_281 95 107 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 107 213 (accept_3_4 94 107 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 107 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 93 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 107 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 92
  107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 107 213 (accept_3_4 91
  107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 107 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 90 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 107 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 89 107 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 107 213 (accept_3_4 88 107 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 107 213 (Polychromatic418967fa.accept_12_3_11_9_1_193 87 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 107 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 86 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 107 213 (accept_3_4 85 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 107 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 84 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 107 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 83 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 107 213 (accept_3_4 82 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 107 213 (Polychromatic418967fa.accept_17_13_5_9_1_1762 81 107 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 107 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 80 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 107 213 (accept_3_4 79 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 107 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 107 213 (Polychromatic418967fa.accept_9_5_8_6_1_281 77 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 107 213 (accept_3_4 76 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 107 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 75 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 107 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 107 213 (accept_3_4 73 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 107 213 (Polychromatic418967fa.accept_15_12_2_3_1_1146 72 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 107 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 71 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 107 213 (accept_3_4 70 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 107 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 69 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 107 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 68 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 107 213 (accept_3_4 67 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 107 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 107 213 (Polychromatic418967fa.accept_9_2_8_6_1_79 65 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 107 213 (accept_3_4 64 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 107 213 (Polychromatic418967fa.accept_12_3_11_9_1_193 63 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 107 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 107 213 (accept_3_4 61 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 107 213 (Polychromatic418967fa.accept_13_8_3_5_1_1636 60 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 107 213 (Polychromatic418967fa.accept_9_5_8_6_1_281 59 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 107 213 (accept_3_4 58 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 107 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 57 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 107 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 56 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 107 213 (accept_3_4 55 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 107 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 107 213 (Polychromatic418967fa.accept_13_1_3_5_1_140 53 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 107 213 (accept_3_4 52 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 107 213 (Polychromatic418967fa.accept_11_7_8_4_1_718 51 107
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 107 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 107 213 (accept_3_4 49 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 107 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 48 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 107 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 47 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 107 213 (accept_3_4 46 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 107 213 (Polychromatic418967fa.accept_10_5_7_3_1_561 45 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 107 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 107 213 (accept_3_4 43 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 107 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 107 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 41 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 107 213 (accept_3_4 40 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 107 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 39 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 107 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 107 213 (accept_3_4 37 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 107 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 36 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 107 213 (Polychromatic418967fa.accept_10_5_7_3_1_561 35 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 107 213 (accept_3_4 34 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 107 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 33 107 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 107 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 107 213 (accept_3_4 31 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 107 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 107 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 29 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 107 213 (accept_3_4 28 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 107 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 27 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 107 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 107 213 (accept_3_4 25 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 107 213 (Polychromatic418967fa.accept_10_4_7_3_1_54 24 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 107 213 (Polychromatic418967fa.accept_9_5_8_6_1_281 23 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 107 213 (accept_3_4 22 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 107 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 21 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 107 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 107 213 (accept_3_4 19 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 107 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 107 213 (Polychromatic418967fa.accept_21_17_2_3_1_4942 17 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 107 213 (accept_3_4 16 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 107 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 15 107 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 107 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 107 213 (accept_3_4 13 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 107 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 12 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 107 213 (Polychromatic418967fa.accept_9_2_8_6_1_79 11 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 107 213 (accept_3_4 10 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 107 213 (Polychromatic418967fa.accept_13_9_3_5_1_1605 9 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 107 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 107 213 (accept_3_4 7 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  107 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 107 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 5 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 107 213 (accept_3_4 4 107 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 107 213 (Polychromatic418967fa.accept_9_3_8_6_1_80 3 107 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 107 213
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 107 213 (accept_3_4 1 107 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 107
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 106 213 (allA_succ_of_accept 105 106 213 (Polychromatic418967fa.accept_24_9_10_21_1_5526 105 106 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 106 213 (accept_3_5 104 106 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50
  103 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 106 213
  (Polychromatic418967fa.accept_7_4_1_3_1_277 102 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 106 213 (accept_3_5 101 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 106 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 100 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 106 213 (accept_3_5 98 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 97 106 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 97 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 106 213
  (Polychromatic418967fa.accept_7_5_1_3_1_103 96 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 106 213 (accept_3_5 95 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 106 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 94 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 106 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 93 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 106 213 (accept_3_5 92 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 91 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 106 213
  (Polychromatic418967fa.accept_12_6_10_9_1_531 90 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 106 213 (accept_3_5 89 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 106 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 88 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 106 213 (accept_3_5 86 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 106 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 85 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 106 213
  (Polychromatic418967fa.accept_9_3_7_6_1_76 84 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 106 213 (accept_3_5 83 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 106 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 82 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 106 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 81 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 106 213 (accept_3_5 80 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 106 213
  (Polychromatic418967fa.accept_10_8_6_3_1_1394 78 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 106 213 (accept_3_5 77 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 106 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 76 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 106 213 (accept_3_5 74 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 106 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 106 213
  (Polychromatic418967fa.accept_7_2_1_3_1_102 72 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 106 213 (accept_3_5 71 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 106 213 (Polychromatic418967fa.accept_17_2_4_9_1_2791 70 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 106 213 (Polychromatic418967fa.accept_10_9_6_3_1_545 69 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 106 213 (accept_3_5 68 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 106 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 106 213
  (Polychromatic418967fa.accept_9_3_7_6_1_76 66 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 106 213 (accept_3_5 65 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 106 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 64 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 106 213 (accept_3_5 62 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 106 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 106 213
  (Polychromatic418967fa.accept_7_4_1_3_1_277 60 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 106 213 (accept_3_5 59 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 106 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 58 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 106 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 57 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 106 213 (accept_3_5 56 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 106 213
  (Polychromatic418967fa.accept_7_5_1_3_1_103 54 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 106 213 (accept_3_5 53 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 106 213 (Polychromatic418967fa.accept_11_8_7_4_1_3011 52 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 106 213 (accept_3_5 50 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 106 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 106 213
  (Polychromatic418967fa.accept_9_3_7_6_1_76 48 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 106 213 (accept_3_5 47 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 106 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 46 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 106 213 (Polychromatic418967fa.accept_16_13_10_5_1_2278 45 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 106 213 (accept_3_5 44 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 106 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 106 213
  (Polychromatic418967fa.accept_12_6_10_9_1_531 42 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 106 213 (accept_3_5 41 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 106 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 40 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 106 213 (accept_3_5 38 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 106 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 106 213
  (Polychromatic418967fa.accept_11_3_7_4_1_1133 36 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 106 213 (accept_3_5 35 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 106 213 (Polychromatic418967fa.accept_15_4_1_3_1_1922 34 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 106 213 (Polychromatic418967fa.accept_7_5_1_3_1_103 33 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 106 213 (accept_3_5 32 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 106 213
  (Polychromatic418967fa.accept_7_2_1_3_1_102 30 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 106 213 (accept_3_5 29 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 106 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 28 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 106 213 (accept_3_5 26 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 106 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 106 213
  (Polychromatic418967fa.accept_18_6_16_15_1_7287 24 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 106 213 (accept_3_5 23 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 106 213 (Polychromatic418967fa.accept_9_4_7_6_1_255 22 106 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 106 213 (Polychromatic418967fa.accept_9_3_7_6_1_76 21 106 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 106 213 (accept_3_5 20 106 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 19
  106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 106 213
  (Polychromatic418967fa.accept_7_4_1_3_1_277 18 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 106 213 (accept_3_5 17 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 106 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 16 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 106 213 (accept_3_5 14 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 106 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 106 213
  (Polychromatic418967fa.accept_7_5_1_3_1_103 12 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 106 213 (accept_3_5 11 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 106 213 (Polychromatic418967fa.accept_9_1_7_6_1_75 10 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 106 213 (Polychromatic418967fa.accept_7_2_1_3_1_102 9 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 106 213 (accept_3_5 8 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 106 213
  (Polychromatic418967fa.accept_12_6_10_9_1_531 6 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 106 213 (accept_3_5 5 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  106 213 (Polychromatic418967fa.accept_7_4_1_3_1_277 4 106 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 106 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 106 213 (accept_3_5 2 106 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 106 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 106 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 106
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 105 213 (allA_succ_of_accept 104 105 213 (Polychromatic418967fa.accept_19_9_10_4_1_8465 104 105 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 105 213
  (Polychromatic418967fa.accept_13_12_1_5_1_1650 103 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 105 213 3 34 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 105 213 (Polychromatic418967fa.accept_11_2_6_4_1_3028 101 105 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 105 213
  (Polychromatic418967fa.accept_8_4_1_5_1_186 100 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 99 105 213 3 33 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 98 105 213 (Polychromatic418967fa.accept_10_8_5_3_1_543 98 105 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 105 213 (Polychromatic418967fa.accept_10_7_5_3_1_542
  97 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 105 213 3 32 35 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 105 213
  (Polychromatic418967fa.accept_13_4_1_5_1_1628 95 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 105 213 (Polychromatic418967fa.accept_13_3_1_5_1_499 94 105 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 105 213 3 31 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 105 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 92
  105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 105 213
  (Polychromatic418967fa.accept_16_11_9_5_1_4412 91 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 105 213 3 30 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 105 213 (Polychromatic418967fa.accept_19_13_10_4_1_4258 89 105 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 105 213
  (Polychromatic418967fa.accept_10_8_5_3_1_543 88 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 105 213 3 29 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 105 213 (Polychromatic418967fa.accept_13_8_1_5_1_3176 86 105 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 105 213
  (Polychromatic418967fa.accept_19_9_10_4_1_8465 85 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 105 213 3 28 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 105 213 (Polychromatic418967fa.accept_25_8_5_13_1_12597 83 105 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 105 213
  (Polychromatic418967fa.accept_10_2_5_3_1_1408 82 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 105 213 3 27 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 105 213 (Polychromatic418967fa.accept_14_10_7_3_1_1022 80 105 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 105 213
  (Polychromatic418967fa.accept_11_2_6_4_1_3028 79 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 105 213 3 26 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 105 213 (Polychromatic418967fa.accept_10_7_5_3_1_542 77 105 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 105 213 (Polychromatic418967fa.accept_8_4_1_5_1_186
  76 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 105 213 3 25 35 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 105 213
  (Polychromatic418967fa.accept_13_9_1_5_1_964 74 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 105 213 (Polychromatic418967fa.accept_13_8_1_5_1_3176 73 105 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 105 213 3 24 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 105 213 (Polychromatic418967fa.accept_13_6_1_5_1_3988
  71 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 105 213
  (Polychromatic418967fa.accept_19_13_10_4_1_4258 70 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 69 105 213 3 23 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 68 105 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 68 105 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 105 213
  (Polychromatic418967fa.accept_10_7_5_3_1_542 67 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 105 213 3 22 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 105 213 (Polychromatic418967fa.accept_16_1_9_5_1_5443 65 105 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 105 213
  (Polychromatic418967fa.accept_13_12_1_5_1_1650 64 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 105 213 3 21 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 105 213 (Polychromatic418967fa.accept_10_2_5_3_1_1408 62 105 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 105 213
  (Polychromatic418967fa.accept_13_9_1_5_1_964 61 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 105 213 3 20 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 105 213 (Polychromatic418967fa.accept_16_11_9_5_1_4412 59 105 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 105 213
  (Polychromatic418967fa.accept_10_8_5_3_1_543 58 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 105 213 3 19 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 105 213 (Polychromatic418967fa.accept_13_4_1_5_1_1628 56 105 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 105 213
  (Polychromatic418967fa.accept_13_3_1_5_1_499 55 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 105 213 3 18 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 105 213 (Polychromatic418967fa.accept_14_11_7_3_1_3416 53 105 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 105 213
  (Polychromatic418967fa.accept_8_4_1_5_1_186 52 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 105 213 3 17 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 105 213 (Polychromatic418967fa.accept_20_10_5_13_1_6727 50 105 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 105 213
  (Polychromatic418967fa.accept_16_1_9_5_1_5443 49 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 105 213 3 16 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 105 213 (Polychromatic418967fa.accept_10_7_5_3_1_542 47 105 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 105 213 (Polychromatic418967fa.accept_11_2_6_4_1_3028
  46 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 105 213 3 15 35 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 105 213
  (Polychromatic418967fa.accept_8_4_1_5_1_186 44 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 105 213 (Polychromatic418967fa.accept_13_4_1_5_1_1628 43 105 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 105 213 3 14 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 105 213
  (Polychromatic418967fa.accept_23_18_13_6_1_12596 41 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 105 213 (Polychromatic418967fa.accept_17_6_3_9_1_7739 40 105 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 105 213 3 13 35 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 105 213
  (Polychromatic418967fa.accept_10_8_5_3_1_543 38 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 105 213 (Polychromatic418967fa.accept_10_7_5_3_1_542 37 105 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 105 213 3 12 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 105 213 (Polychromatic418967fa.accept_11_2_6_4_1_3028
  35 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 105 213
  (Polychromatic418967fa.accept_13_8_1_5_1_3176 34 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 105 213 3 11 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 105 213 (Polychromatic418967fa.accept_10_2_5_3_1_1408 32 105 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 105 213
  (Polychromatic418967fa.accept_29_2_18_10_1_12595 31 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 30 105 213 3 10 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 105 213 (Polychromatic418967fa.accept_13_3_1_5_1_499 29 105 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 105 213
  (Polychromatic418967fa.accept_8_4_1_5_1_186 28 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 105 213 3 9 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 105 213 (Polychromatic418967fa.accept_24_2_9_21_1_12594 26 105 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 105 213
  (Polychromatic418967fa.accept_13_12_1_5_1_1650 25 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 105 213 3 8 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 105 213 (Polychromatic418967fa.accept_17_6_3_9_1_7739 23 105 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 105 213 (Polychromatic418967fa.accept_10_2_5_3_1_1408 22 105
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 105 213 3 7 35 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 105 213
  (Polychromatic418967fa.accept_8_4_1_5_1_186 20 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 105 213 (Polychromatic418967fa.accept_13_6_1_5_1_3988 19 105 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 105 213 3 6 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 105 213 (Polychromatic418967fa.accept_10_7_5_3_1_542
  17 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 105 213
  (Polychromatic418967fa.accept_13_3_1_5_1_499 16 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 105 213 3 5 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 105 213 (Polychromatic418967fa.accept_16_14_9_5_1_4388 14 105 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 105 213 (Polychromatic418967fa.accept_11_2_6_4_1_3028 13 105
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 105 213 3 4 35 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 105 213
  (Polychromatic418967fa.accept_14_11_7_3_1_3416 11 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 105 213 (Polychromatic418967fa.accept_14_10_7_3_1_1022 10 105 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 105 213 3 3 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 105 213 (Polychromatic418967fa.accept_10_8_5_3_1_543 8 105 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 105 213
  (Polychromatic418967fa.accept_10_7_5_3_1_542 7 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 105 213 3 2 35 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 105 213 (Polychromatic418967fa.accept_28_5_21_17_1_12593 5 105 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 105 213 (Polychromatic418967fa.accept_8_4_1_5_1_186 4 105 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 105 213 3 1 35 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 105 213
  (Polychromatic418967fa.accept_10_2_5_3_1_1408 2 105 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 105 213 (Polychromatic418967fa.accept_16_1_9_5_1_5443 1 105 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 105
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 104 213 (allA_succ_of_accept 103 104 213 (accept_3_4 103 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 102 104 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 102 104 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 104 213 (Polychromatic418967fa.accept_6_5_2_3_1_81 101 104
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 104 213 (accept_3_4 100 104
  213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 104 213
  (Polychromatic418967fa.accept_10_9_4_3_1_539 99 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 104 213 (Polychromatic418967fa.accept_9_8_5_6_1_538 98 104 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 104 213 (accept_3_4 97 104 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 104 213 (Polychromatic418967fa.accept_17_11_2_9_1_6358 96 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 95 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 104 213 (accept_3_4 94 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 104 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 93 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 104 213 (Polychromatic418967fa.accept_9_2_5_6_1_536 92 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 104 213 (accept_3_4 91 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 104 213 (Polychromatic418967fa.accept_12_6_8_9_1_553 90 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 89 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 104 213 (accept_3_4 88 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 104 213 (Polychromatic418967fa.accept_10_7_4_3_1_560 87 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 104 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 86 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 104 213 (accept_3_4 85 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 104 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 84 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 83 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 104 213 (accept_3_4 82 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 104 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 81 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 104 213 (Polychromatic418967fa.accept_9_8_5_6_1_538 80 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 104 213 (accept_3_4 79 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 104 213 (Polychromatic418967fa.accept_12_6_8_9_1_553 78 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 77 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 104 213 (accept_3_4 76 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 104 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 75 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 104 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 74 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 104 213 (accept_3_4 73 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 104 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 72 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 71 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 104 213 (accept_3_4 70 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 104 213 (Polychromatic418967fa.accept_10_9_4_3_1_539 69 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 104 213 (Polychromatic418967fa.accept_16_4_8_5_1_3317 68 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 104 213 (accept_3_4 67 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 104 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 66 104 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 65 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 104 213 (accept_3_4 64 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 104 213 (Polychromatic418967fa.accept_20_3_4_13_1_3824 63 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 104 213 (Polychromatic418967fa.accept_9_8_5_6_1_538 62 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 104 213 (accept_3_4 61 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 104 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 60 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 59 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 104 213 (accept_3_4 58 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 104 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 57 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 104 213 (Polychromatic418967fa.accept_9_2_5_6_1_536 56 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 104 213 (accept_3_4 55 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 104 213 (Polychromatic418967fa.accept_11_10_5_4_1_711 54 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 53 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 104 213 (accept_3_4 52 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 104 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 51 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 104 213 (Polychromatic418967fa.accept_23_4_12_6_1_12592 50 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 104 213 (accept_3_4 49 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 104 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 48 104 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 47 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 104 213 (accept_3_4 46 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 104 213 (Polychromatic418967fa.accept_16_13_8_5_1_3298 45 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 104 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 44 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 104 213 (accept_3_4 43 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 104 213 (Polychromatic418967fa.accept_12_6_8_9_1_553 42 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 41 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 104 213 (accept_3_4 40 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 104 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 39 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 104 213 (Polychromatic418967fa.accept_9_2_5_6_1_536 38 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 104 213 (accept_3_4 37 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 104 213 (Polychromatic418967fa.accept_16_4_8_5_1_3317 36 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 35 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 104 213 (accept_3_4 34 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 104 213 (Polychromatic418967fa.accept_19_14_9_4_1_7029 33 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 104 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 32 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 104 213 (accept_3_4 31 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 104 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 30 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 29 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 104 213 (accept_3_4 28 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 104 213 (Polychromatic418967fa.accept_10_7_4_3_1_560 27 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 104 213 (Polychromatic418967fa.accept_9_8_5_6_1_538 26 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 104 213 (accept_3_4 25 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 104 213 (Polychromatic418967fa.accept_14_10_6_3_1_1055 24 104 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 23 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 104 213 (accept_3_4 22 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 104 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 21 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 104 213 (Polychromatic418967fa.accept_9_2_5_6_1_536 20 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 104 213 (accept_3_4 19 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 104 213 (Polychromatic418967fa.accept_7_4_6_3_1_271 18 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 17 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 104 213 (accept_3_4 16 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 104 213 (Polychromatic418967fa.accept_19_15_9_4_1_8483 15 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 104 213 (Polychromatic418967fa.accept_19_14_9_4_1_7029 14 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 104 213 (accept_3_4 13 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 104 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 12 104 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 11 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 104 213 (accept_3_4 10 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  104 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 9 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 104 213 (Polychromatic418967fa.accept_9_8_5_6_1_538 8 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 104 213 (accept_3_4 7 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 104 213 (Polychromatic418967fa.accept_12_6_8_9_1_553 6 104 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 104 213
  (Polychromatic418967fa.accept_6_5_2_3_1_81 5 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 104 213 (accept_3_4 4 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  104 213 (Polychromatic418967fa.accept_9_3_5_6_1_253 3 104 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 104 213 (Polychromatic418967fa.accept_7_2_6_3_1_100 2 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 104 213 (accept_3_4 1 104 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 104
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  103 213 (allA_succ_of_accept 102 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 103 213 (accept_3_5 101 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 100 103 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 100 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 103 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 99 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 103 213 (accept_3_5 98 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 103 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 97 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 103 213 (Polychromatic418967fa.accept_14_12_5_3_1_1011 96 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 103 213 (accept_3_5 95 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 103 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 103 213
  (Polychromatic418967fa.accept_7_2_5_3_1_98 93 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 103 213 (accept_3_5 92 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 103 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 91 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 103 213 (accept_3_5 89 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 103 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 88 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 103 213
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 87 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 103 213 (accept_3_5 86 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 103 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 85 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 103 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 84 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 103 213 (accept_3_5 83 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 103 213
  (Polychromatic418967fa.accept_19_5_8_4_1_4289 81 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 103 213 (accept_3_5 80 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 103 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 79 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 103 213 (accept_3_5 77 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 103 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 103 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 75 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 103 213 (accept_3_5 74 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 103 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 73 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 103 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 72 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 103 213 (accept_3_5 71 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 103 213
  (Polychromatic418967fa.accept_13_4_12_5_1_476 69 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 103 213 (accept_3_5 68 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 103 213 (Polychromatic418967fa.accept_13_2_12_5_1_1602 67 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 103 213 (accept_3_5 65 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 103 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 103 213
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 63 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 103 213 (accept_3_5 62 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 103 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 61 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 103 213 (Polychromatic418967fa.accept_13_8_12_5_1_1604 60 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 103 213 (accept_3_5 59 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 103 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 103 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 57 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 103 213 (accept_3_5 56 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 103 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 55 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 103 213 (accept_3_5 53 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 103 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 103 213
  (Polychromatic418967fa.accept_7_2_5_3_1_98 51 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 103 213 (accept_3_5 50 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 103 213 (Polychromatic418967fa.accept_17_15_1_9_1_10058 49 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 103 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 48 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 103 213 (accept_3_5 47 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 103 213
  (Polychromatic418967fa.accept_13_6_12_5_1_2304 45 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 103 213 (accept_3_5 44 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 103 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 43 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 103 213 (accept_3_5 41 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 103 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 103 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 39 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 103 213 (accept_3_5 38 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 103 213 (Polychromatic418967fa.accept_7_2_5_3_1_98 37 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 103 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 36 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 103 213 (accept_3_5 35 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 103 213
  (Polychromatic418967fa.accept_13_7_12_5_1_1603 33 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 103 213 (accept_3_5 32 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 103 213 (Polychromatic418967fa.accept_15_1_13_3_1_2002 31 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 103 213 (accept_3_5 29 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 103 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 103 213
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 27 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 103 213 (accept_3_5 26 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 103 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 25 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 103 213 (Polychromatic418967fa.accept_15_9_13_3_1_535 24 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 103 213 (accept_3_5 23 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 103 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 103 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 21 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 103 213 (accept_3_5 20 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 103 213 (Polychromatic418967fa.accept_9_1_4_6_1_5 19 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 103 213 (accept_3_5 17 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 103 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 103 213
  (Polychromatic418967fa.accept_7_1_5_3_1_268 15 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 103 213 (accept_3_5 14 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 103 213 (Polychromatic418967fa.accept_19_13_8_4_1_7047 13 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 103 213 (Polychromatic418967fa.accept_9_3_4_6_1_252 12 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 103 213 (accept_3_5 11 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 103 213
  (Polychromatic418967fa.accept_7_2_5_3_1_98 9 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 103 213 (accept_3_5 8 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  103 213 (Polychromatic418967fa.accept_9_7_4_6_1_273 7 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 103 213 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 103 213 (accept_3_5 5 103 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 103 213 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 103 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 103 213
  (Polychromatic418967fa.accept_9_3_4_6_1_252 3 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 103 213 (accept_3_5 2 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  103 213 (Polychromatic418967fa.accept_7_1_5_3_1_268 1 103 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 103
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  102 213 (allA_succ_of_accept 101 102 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 101 102 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 102 213 (Polychromatic418967fa.accept_9_1_3_6_1_70
  100 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 99 102 213 3 33 34 71
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 102 213
  (Polychromatic418967fa.accept_9_8_3_6_1_533 98 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 102 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 97 102 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 102 213 3 32 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 102 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 95
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 102 213
  (Polychromatic418967fa.accept_9_4_3_6_1_532 94 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 93 102 213 3 31 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 92 102 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 92 102 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 102 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 91
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 102 213 3 30 34 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 102 213
  (Polychromatic418967fa.accept_9_8_3_6_1_533 89 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 102 213 (Polychromatic418967fa.accept_9_7_3_6_1_270 88 102 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 102 213 3 29 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 102 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 86
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 102 213
  (Polychromatic418967fa.accept_7_1_4_3_1_21 85 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 102 213 3 28 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 102 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 83 102 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 102 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 82
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 102 213 3 27 34 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 102 213
  (Polychromatic418967fa.accept_9_8_3_6_1_533 80 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 102 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 102 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 102 213 3 26 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 102 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 77
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 102 213
  (Polychromatic418967fa.accept_7_6_4_3_1_266 76 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 102 213 3 25 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 102 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 74 102 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 102 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 73
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 102 213 3 24 34 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 102 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 71 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 102 213 (Polychromatic418967fa.accept_9_7_3_6_1_270 70 102 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 102 213 3 23 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 102 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 68
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 102 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 67 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 102 213 3 22 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 102 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 65 102 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 102 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 64
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 102 213 3 21 34 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 102 213
  (Polychromatic418967fa.accept_7_6_4_3_1_266 62 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 102 213 (Polychromatic418967fa.accept_9_7_3_6_1_270 61 102 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 102 213 3 20 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 102 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 59
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 102 213
  (Polychromatic418967fa.accept_9_4_3_6_1_532 58 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 102 213 3 19 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 102 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 56 102 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 102 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 55
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 102 213 3 18 34 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 102 213
  (Polychromatic418967fa.accept_9_8_3_6_1_533 53 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 102 213 (Polychromatic418967fa.accept_9_7_3_6_1_270 52 102 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 102 213 3 17 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 102 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 50
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 102 213
  (Polychromatic418967fa.accept_9_4_3_6_1_532 49 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 102 213 3 16 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 102 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 102 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 102 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 46
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 102 213 3 15 34 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 102 213
  (Polychromatic418967fa.accept_9_8_3_6_1_533 44 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 102 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 102 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 102 213 3 14 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 102 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 41
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 102 213
  (Polychromatic418967fa.accept_9_4_3_6_1_532 40 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 102 213 3 13 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 102 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 38 102 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 102 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 37
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 102 213 3 12 34 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 102 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 102 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 34 102 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 102 213 3 11 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 102 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 32
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 102 213
  (Polychromatic418967fa.accept_4_3_2_1_1_50 31 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 102 213 3 10 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 102 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 29 102 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 102 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 28
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 102 213 3 9 34 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 102 213
  (Polychromatic418967fa.accept_9_8_3_6_1_533 26 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 102 213 (Polychromatic418967fa.accept_9_7_3_6_1_270 25 102 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 102 213 3 8 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 102 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 23
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 102 213
  (Polychromatic418967fa.accept_7_1_4_3_1_21 22 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 102 213 3 7 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 102 213 (Polychromatic418967fa.accept_7_6_4_3_1_266 20 102 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 102 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 102 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 102 213 3 6 34 71 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 102 213
  (Polychromatic418967fa.accept_9_8_3_6_1_533 17 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 102 213 (Polychromatic418967fa.accept_9_7_3_6_1_270 16 102 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 102 213 3 5 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 102 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 14
  102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 102 213
  (Polychromatic418967fa.accept_7_6_4_3_1_266 13 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 102 213 3 4 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 102 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 102 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 102 213 (Polychromatic418967fa.accept_9_1_3_6_1_70 10 102 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 102 213 3 3 34 71 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 102 213
  (Polychromatic418967fa.accept_7_1_4_3_1_21 8 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 102 213 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 102 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 102 213 3 2 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 102 213 (Polychromatic418967fa.accept_9_5_3_6_1_269 5 102 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 102 213
  (Polychromatic418967fa.accept_9_4_3_6_1_532 4 102 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 102 213 3 1 34 71 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 102 213 (Polychromatic418967fa.accept_9_2_3_6_1_88 2 102 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 102 213 (Polychromatic418967fa.accept_7_1_4_3_1_21 1 102 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 102
  213)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  101 213 (allA_succ_of_accept 100 101 213 (accept_3_4 100 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 101 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 99 101 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 101 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 98 101 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 101 213 (accept_3_4 97 101 213
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 101 213
  (Polychromatic418967fa.accept_15_6_11_3_1_1172 96 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 101 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 95 101 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 101 213 (accept_3_4 94 101 213 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 101 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 93 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 101 213 (Polychromatic418967fa.accept_6_2_5_3_1_16 92
  101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 101 213 (accept_3_4 91
  101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 101 213
  (Polychromatic418967fa.accept_20_10_1_13_1_3848 90 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 101 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 89 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 101 213 (accept_3_4 88 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 101 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 87 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 101 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 86 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 101 213 (accept_3_4 85 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 101 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 84 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 101 213 (Polychromatic418967fa.accept_11_6_2_4_1_1703 83 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 101 213 (accept_3_4 82 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 101 213 (Polychromatic418967fa.accept_15_6_11_3_1_1172 81 101
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 101 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 80 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 101 213 (accept_3_4 79 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 101 213 (Polychromatic418967fa.accept_10_8_1_3_1_1374 78 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 101 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 77 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 101 213 (accept_3_4 76 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 101 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 75 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 101 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 74 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 101 213 (accept_3_4 73 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 101 213 (Polychromatic418967fa.accept_10_2_1_3_1_233 72 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 101 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 71 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 101 213 (accept_3_4 70 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 101 213 (Polychromatic418967fa.accept_13_4_10_5_1_1644 69 101 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 101 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 68 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 101 213 (accept_3_4 67 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 101 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 66 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 101 213 (Polychromatic418967fa.accept_21_2_17_3_1_9644 65 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 101 213 (accept_3_4 64 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 101 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 63 101
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 101 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 62 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 101 213 (accept_3_4 61 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 101 213 (Polychromatic418967fa.accept_13_8_10_5_1_977 60 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 101 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 59 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 101 213 (accept_3_4 58 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 101 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 57 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 101 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 56 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 101 213 (accept_3_4 55 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 101 213 (Polychromatic418967fa.accept_13_2_10_5_1_1643 54 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 101 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 53 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 101 213 (accept_3_4 52 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 101 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 51 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 101 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 50 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 101 213 (accept_3_4 49 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 101 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 48 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 101 213 (Polychromatic418967fa.accept_13_8_10_5_1_977 47 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 101 213 (accept_3_4 46 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 101 213 (Polychromatic418967fa.accept_13_6_10_5_1_1648 45 101
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 101 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 101 213 (accept_3_4 43 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 101 213 (Polychromatic418967fa.accept_10_2_1_3_1_233 42 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 101 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 41 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 101 213 (accept_3_4 40 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 101 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 39 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 101 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 38 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 101 213 (accept_3_4 37 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 101 213 (Polychromatic418967fa.accept_15_6_11_3_1_1172 36 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 101 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 35 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 101 213 (accept_3_4 34 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 101 213 (Polychromatic418967fa.accept_21_12_17_3_1_11145 33 101 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 101 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 101 213 (accept_3_4 31 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 101 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 30 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 101 213 (Polychromatic418967fa.accept_15_14_11_3_1_1957 29 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 101 213 (accept_3_4 28 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 101 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 27 101
  213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 101 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 26 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 101 213 (accept_3_4 25 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 101 213 (Polychromatic418967fa.accept_18_6_11_15_1_7255 24 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 101 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 23 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 101 213 (accept_3_4 22 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 101 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 21 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 101 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 101 213 (accept_3_4 19 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 101 213 (Polychromatic418967fa.accept_10_8_1_3_1_1374 18 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 101 213 (Polychromatic418967fa.accept_9_8_2_6_1_875 17 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 101 213 (accept_3_4 16 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 101 213 (Polychromatic418967fa.accept_12_3_5_9_1_176 15 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 101 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 14 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 101 213 (accept_3_4 13 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 101 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 12 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 101 213 (Polychromatic418967fa.accept_27_11_20_24_1_6652 11 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 101 213 (accept_3_4 10 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 101 213 (Polychromatic418967fa.accept_11_9_2_4_1_707 9 101 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 101 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 101 213 (accept_3_4 7 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  101 213 (Polychromatic418967fa.accept_11_6_2_4_1_1703 6 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 101 213 (Polychromatic418967fa.accept_9_5_2_6_1_265 5 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 101 213 (accept_3_4 4 101 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 101 213 (Polychromatic418967fa.accept_9_3_2_6_1_264 3 101 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 101 213
  (Polychromatic418967fa.accept_6_2_5_3_1_16 2 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 101 213 (accept_3_4 1 101 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 101
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  100 213 (allA_succ_of_accept 99 100 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 99 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 100 213 (accept_3_5 98 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 97 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 97 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 100 213
  (Polychromatic418967fa.accept_7_5_2_3_1_106 96 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 100 213 (accept_3_5 95 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 100 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 94 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 100 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 93 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 100 213 (accept_3_5 92 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 91 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 100 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 90 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 100 213 (accept_3_5 89 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 100 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 88 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 100 213 (Polychromatic418967fa.accept_26_9_22_5_1_12591 87 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 100 213 (accept_3_5 86 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 85 100 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 100 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 84 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 100 213 (accept_3_5 83 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 100 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 82 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 100 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 81 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 100 213 (accept_3_5 80 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 79 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 100 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 78 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 100 213 (accept_3_5 77 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 100 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 76 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 100 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 75 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 100 213 (accept_3_5 74 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 100 213
  (Polychromatic418967fa.accept_16_8_4_5_1_4379 72 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 100 213 (accept_3_5 71 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 100 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 70 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 100 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 69 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 100 213 (accept_3_5 68 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 100 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 66 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 100 213 (accept_3_5 65 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 100 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 64 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 100 213 (Polychromatic418967fa.accept_11_8_1_4_1_2318 63 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 100 213 (accept_3_5 62 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 100 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 100 213
  (Polychromatic418967fa.accept_16_12_4_5_1_2273 60 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 100 213 (accept_3_5 59 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 100 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 58 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 100 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 57 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 100 213 (accept_3_5 56 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 100 213
  (Polychromatic418967fa.accept_7_5_2_3_1_106 54 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 100 213 (accept_3_5 53 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 100 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 52 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 100 213 (Polychromatic418967fa.accept_15_6_10_3_1_2844 51 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 100 213 (accept_3_5 50 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 100 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 100 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 48 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 100 213 (accept_3_5 47 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 100 213 (Polychromatic418967fa.accept_19_8_5_4_1_4248 46 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 100 213 (Polychromatic418967fa.accept_18_9_10_15_1_7254 45 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 100 213 (accept_3_5 44 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 100 213
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 100 213
  (Polychromatic418967fa.accept_12_6_4_9_1_544 42 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 100 213 (accept_3_5 41 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 100 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 40 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 100 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 39 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 100 213 (accept_3_5 38 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 100 213
  (Polychromatic418967fa.accept_7_1_2_3_1_257 36 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 100 213 (accept_3_5 35 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 100 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 34 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 100 213 (Polychromatic418967fa.accept_7_5_2_3_1_106 33 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 100 213 (accept_3_5 32 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 100 213
  (Polychromatic418967fa.accept_9_3_1_6_1_86 30 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 100 213 (accept_3_5 29 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 100 213 (Polychromatic418967fa.accept_13_2_9_5_1_959 28 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 100 213 (Polychromatic418967fa.accept_7_6_2_3_1_107 27 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 100 213 (accept_3_5 26 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 100 213
  (Polychromatic418967fa.accept_15_9_10_3_1_2845 24 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 100 213 (accept_3_5 23 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 100 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 22 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 100 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 21 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 100 213 (accept_3_5 20 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 100 213
  (Polychromatic418967fa.accept_12_6_4_9_1_544 18 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 100 213 (accept_3_5 17 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 100 213 (Polychromatic418967fa.accept_9_7_1_6_1_261 16 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 100 213 (Polychromatic418967fa.accept_7_1_2_3_1_257 15 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 100 213 (accept_3_5 14 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 100 213
  (Polychromatic418967fa.accept_7_5_2_3_1_106 12 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 100 213 (accept_3_5 11 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 100 213 (Polychromatic418967fa.accept_21_10_16_3_1_8047 10 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 100 213 (Polychromatic418967fa.accept_8_1_4_5_1_48 9 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 100 213 (accept_3_5 8 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 100 213
  (Polychromatic418967fa.accept_7_6_2_3_1_107 6 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 100 213 (accept_3_5 5 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  100 213 (Polychromatic418967fa.accept_9_4_1_6_1_284 4 100 213 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 100 213 (Polychromatic418967fa.accept_9_3_1_6_1_86 3 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 100 213 (accept_3_5 2 100 213 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 100 213 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 100 213 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 100
  213))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (Polychromatic418967fa.branch_213_segment_000)))))))))))))))))))))))))))))))))))))))))))))))))))))))))


