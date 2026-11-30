-- Prove2me | Definitions.hex_15.hex_2d.Def_Polychromatic418967fa_Branch248_Segment001
-- name    : Polychromatic418967fa_Branch248_Segment001
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:43:52.551358+00:00
-- url     : https://prove2.me/theorems/152d0d45-0a75-453b-bd61-8fdd2c224acb
-- title:
--   Polychromatic branch proof segment
-- statement:
--   Checked segment of the pinned Polychromatic branch proof. Kernel types, definition values and allowed axioms match the original proof.
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/FourThree/Compute.lean

import Definitions.hex_c1.hex_a3.Def_Polychromatic418967fa_Helpers016
import Definitions.hex_1f.hex_1e.Def_Polychromatic418967fa_Branch248_Segment000
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.defProp false

def Polychromatic418967fa.branch_248_segment_001 : allB 219 248 :=
  allB_succ' 31 218 248 (Eq.refl Bool.true) (allA_succ_of_gcd 30 218 248 2 15 109 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 218 248
  (Polychromatic418967fa.accept_12_5_2_8_1_172 29 218 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 218 248 2 14 109 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 27 218 248 (Polychromatic418967fa.accept_19_8_9_1_1_3990 27 218 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 218 248 2 13 109 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 218 248 (accept_3_2 25 218 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 218 248 2 12 109 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 218 248
  (Polychromatic418967fa.accept_7_2_1_3_1_102 23 218 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 218 248 2 11 109 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 218 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 21 218 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 218 248 2 10 109 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 218 248 (accept_3_2 19 218 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 218 248 2 9 109 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 218 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 17
  218 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 218 248 2 8 109 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 218 248
  (Polychromatic418967fa.accept_9_6_2_5_1_506 15 218 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 218 248 2 7 109 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 218 248 (accept_3_2 13 218 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 218 248 2 6 109 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 218 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 11 218 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 218 248 2 5 109 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 218 248
  (Polychromatic418967fa.accept_7_2_1_3_1_102 9 218 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 218 248 2 4 109 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 7 218 248 (accept_3_2 7 218 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 218 248 2 3 109 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 5 218 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 5 218 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 218 248 2 2 109 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 218 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 3 218 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 218 248 2 1 109 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 1 218 248 (accept_3_2 1 218 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 218
  248))))))))))))))))))))))))))))))) (allB_succ' 32 217 248 (Eq.refl Bool.true) (allA_of_3_0 32 217 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allB_succ' 33 216 248 (Eq.refl Bool.true) (allA_succ_of_gcd 32 216 248 8 4 27 31
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 216 248
  (accept_3_2 31 216 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 216 248 2 15 108 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 216 248
  (Polychromatic418967fa.accept_15_14_6_8_1_1410 29 216 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 216 248 4 7 54 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 216 248 (Polychromatic418967fa.accept_19_8_7_1_1_6801 27 216 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 216 248 2 13 108 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 216 248 (accept_3_2 25 216 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 24 216 248 8 3 27 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 216 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 23 216 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 216 248 2 11 108 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 216 248
  (Polychromatic418967fa.accept_19_2_7_1_1_2808 21 216 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 216 248 4 5 54 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 216 248 (accept_3_2 19 216 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18
  216 248 2 9 108 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 216 248 (Polychromatic418967fa.accept_14_3_6_10_1_752 17 216 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 216 248 8 2 27 31 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 216 248
  (Polychromatic418967fa.accept_21_15_6_17_1_7466 15 216 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 14 216 248 2 7 108 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 13 216 248 (accept_3_2 13 216 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 216 248 4 3 54 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 216 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 11 216 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 216 248 2 5 108 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 216 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 9
  216 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 216 248 8 1 27 31 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 216 248 (accept_3_2 7
  216 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 216 248 2 3 108 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 216 248
  (Polychromatic418967fa.accept_13_5_8_1_1_2161 5 216 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 4 216 248 4 1 54 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 3 216 248 (Polychromatic418967fa.accept_10_3_6_8_1_1169 3 216 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 216 248 2 1 108 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 216 248 (accept_3_2 1 216 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 216 248))))))))))))))))))))))))))))))))) (allB_succ' 34 215 248 (Eq.refl Bool.true)
  (allA_succ_of_accept 33 215 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 215 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 215 248 (Polychromatic418967fa.accept_10_2_5_8_1_139 32 215
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 215 248 (accept_3_2 31 215
  248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 215 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 30 215 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 215 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 29 215 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 215 248 (accept_3_2 28 215 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 215 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 215 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 215 248 (Polychromatic418967fa.accept_12_2_11_8_1_504
  26 215 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 215 248 (accept_3_2 25
  215 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 215 248
  (Polychromatic418967fa.accept_9_6_8_5_1_837 24 215 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 215 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 23 215 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 215 248 (accept_3_2 22 215 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 215 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 215 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 215 248 (Polychromatic418967fa.accept_9_2_8_5_1_228
  20 215 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 215 248 (accept_3_2 19
  215 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 215 248
  (Polychromatic418967fa.accept_15_3_5_8_1_1387 18 215 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 215 248 (Polychromatic418967fa.accept_10_7_5_8_1_1167 17 215 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 215 248 (accept_3_2 16 215 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 215 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 215 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 215 248 (Polychromatic418967fa.accept_12_2_11_8_1_504
  14 215 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 215 248 (accept_3_2 13
  215 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 215 248
  (Polychromatic418967fa.accept_9_3_8_5_1_65 12 215 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 215 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 11 215 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 215 248 (accept_3_2 10 215 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 215 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 215 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 215 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 8
  215 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 215 248 (accept_3_2 7 215
  248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 215 248
  (Polychromatic418967fa.accept_9_6_8_5_1_837 6 215 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 215 248 (Polychromatic418967fa.accept_19_5_6_1_1_5366 5 215 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 215 248 (accept_3_2 4 215 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 215 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 215 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 215 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 2
  215 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 215 248 (accept_3_2 1 215
  248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 215 248)))))))))))))))))))))))))))))))))) (allB_succ' 35 214
  248 (Eq.refl Bool.true) (allA_of_3_0 35 214 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 36 213 248
  (Eq.refl Bool.true) (allA_succ_of_accept 35 213 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 35 213 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 213 248 (accept_3_2 34 213 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 213 248 (Polychromatic418967fa.accept_17_16_9_10_1_3962 33 213
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 213 248
  (Polychromatic418967fa.accept_13_6_5_1_1_834 32 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 213 248 (accept_3_2 31 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 213 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 30 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 213 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 29 213 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 213 248 (accept_3_2 28 213 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 213 248 (Polychromatic418967fa.accept_14_13_3_10_1_2159 27 213 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 213 248
  (Polychromatic418967fa.accept_9_8_6_5_1_513 26 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 213 248 (accept_3_2 25 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 213 248 (Polychromatic418967fa.accept_11_2_4_6_1_2412 24 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 213 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 23 213 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 213 248 (accept_3_2 22 213 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 213 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 21 213 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 213 248
  (Polychromatic418967fa.accept_9_2_6_5_1_227 20 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 213 248 (accept_3_2 19 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 213 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 18 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 213 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 17 213 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 213 248 (accept_3_2 16 213 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 213 248 (Polychromatic418967fa.accept_10_5_3_8_1_1165 15 213 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 213 248
  (Polychromatic418967fa.accept_20_14_13_8_1_4847 14 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 213 248 (accept_3_2 13 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 213 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 12 213 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 213 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 11 213 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 213 248 (accept_3_2 10 213 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 213 248 (Polychromatic418967fa.accept_13_9_5_1_1_1382
  9 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 213 248
  (Polychromatic418967fa.accept_9_8_6_5_1_513 8 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 213 248 (accept_3_2 7 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  213 248 (Polychromatic418967fa.accept_10_6_3_8_1_1660 6 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 213 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 5 213 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 213 248 (accept_3_2 4 213 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 213 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 3 213 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 213 248
  (Polychromatic418967fa.accept_9_2_6_5_1_227 2 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 213 248 (accept_3_2 1 213 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 213
  248)))))))))))))))))))))))))))))))))))) (allB_succ' 37 212 248 (Eq.refl Bool.true) (allA_succ_of_gcd 36 212 248 4 9 53
  62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 212 248
  (Polychromatic418967fa.accept_10_5_2_8_1_135 35 212 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 212 248 2 17 106 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 212 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 33 212 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 212 248 4 8 53 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 212 248 (accept_3_2 31 212 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 212 248 2 15 106 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 212 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 29
  212 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 212 248 4 7 53 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 212 248
  (Polychromatic418967fa.accept_7_6_2_3_1_107 27 212 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 212 248 2 13 106 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 212 248 (accept_3_2 25 212 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 212 248 4 6 53 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 212 248 (Polychromatic418967fa.accept_13_10_4_1_1_2142 23 212 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 212 248 2 11 106 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 212 248 (Polychromatic418967fa.accept_15_6_2_8_1_2223
  21 212 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 212 248 4 5 53 62
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 212 248
  (accept_3_2 19 212 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 212 248 2 9 106 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 212 248
  (Polychromatic418967fa.accept_16_1_4_8_1_3434 17 212 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 212 248 4 4 53 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 15 212 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 15 212 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 212 248 2 7 106 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 212 248 (accept_3_2 13 212 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 12 212 248 4 3 53 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 212 248 (Polychromatic418967fa.accept_16_11_4_8_1_3435 11 212
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 212 248 2 5 106 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 212 248
  (Polychromatic418967fa.accept_11_9_3_6_1_797 9 212 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 212 248 4 2 53 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 212 248 (accept_3_2 7 212 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 212
  248 2 3 106 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  212 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 5 212 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 212 248 4 1 53 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 3 212 248 (Polychromatic418967fa.accept_13_3_4_1_1_363 3 212 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 212 248 2 1 106 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 212 248 (accept_3_2 1 212 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 212 248))))))))))))))))))))))))))))))))))))) (allB_succ' 38 211 248 (Eq.refl
  Bool.true) (allA_of_3_0 38 211 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 39 210 248 (Eq.refl Bool.true)
  (allA_succ_of_gcd 38 210 248 2 19 105 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 210 248 (accept_3_2 37 210 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 210 248 2 18 105 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 210 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 35 210 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 210 248 2 17 105 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 210 248
  (Polychromatic418967fa.accept_9_6_3_5_1_240 33 210 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 210 248 2 16 105 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 210 248 (accept_3_2 31 210 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 210 248 2 15 105 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 210 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 29 210 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 210 248 2 14 105 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 210 248
  (Polychromatic418967fa.accept_11_5_1_6_1_774 27 210 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 210 248 2 13 105 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 210 248 (accept_3_2 25 210 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 210 248 2 12 105 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 210 248 (Polychromatic418967fa.accept_24_23_18_8_1_4564 23 210 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 210 248 2 11 105 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 210 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 21 210 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 210 248 2 10 105 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 210 248 (accept_3_2 19 210 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 210 248 2 9 105 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 210 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 17 210 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 210 248 2 8 105 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 210 248
  (Polychromatic418967fa.accept_9_6_3_5_1_240 15 210 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 210 248 2 7 105 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 210 248 (accept_3_2 13 210 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 210 248 2 6 105 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 210 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 11 210 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 210 248 2 5 105 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 210 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 9 210 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 210 248 2 4 105 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 7 210 248 (accept_3_2 7 210 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 210 248 2 3 105 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 5 210 248 (Polychromatic418967fa.accept_11_5_1_6_1_774 5 210 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 210 248 2 2 105 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 210 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 3 210 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 210 248 2 1 105 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 1 210 248 (accept_3_2 1 210 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 210
  248))))))))))))))))))))))))))))))))))))))) (allB_succ' 40 209 248 (Eq.refl Bool.true) (allA_succ_of_accept 39 209 248
  (Polychromatic418967fa.accept_6_3_5_2_1_12 39 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 209 248 (Polychromatic418967fa.accept_12_2_5_8_1_159 38 209 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 209 248 (accept_3_2 37 209 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 209 248 (Polychromatic418967fa.accept_15_6_14_8_1_245 36 209 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 209 248
  (Polychromatic418967fa.accept_9_8_2_5_1_237 35 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 209 248 (accept_3_2 34 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 209 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 209 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 32 209 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 209 248 (accept_3_2 31 209 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 209 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 30 209 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 209 248
  (Polychromatic418967fa.accept_17_12_5_10_1_5160 29 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 209 248 (accept_3_2 28 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 209 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 209 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 209 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 26 209 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 209 248 (accept_3_2 25 209 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 209 248 (Polychromatic418967fa.accept_9_6_2_5_1_506
  24 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 209 248
  (Polychromatic418967fa.accept_7_2_6_3_1_100 23 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 209 248 (accept_3_2 22 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 209 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 209 248 (Polychromatic418967fa.accept_15_5_14_8_1_1376 20 209 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 209 248 (accept_3_2 19 209 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 209 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 18 209 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 209 248
  (Polychromatic418967fa.accept_9_8_2_5_1_237 17 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 209 248 (accept_3_2 16 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 209 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 209 248 (Polychromatic418967fa.accept_10_4_9_8_1_125 14 209 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 209 248 (accept_3_2 13 209 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 209 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 12 209 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 209 248
  (Polychromatic418967fa.accept_7_4_6_3_1_271 11 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 209 248 (accept_3_2 10 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  209 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 209 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 8 209 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 209 248 (accept_3_2 7 209 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 209 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 6 209 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 209 248
  (Polychromatic418967fa.accept_15_5_14_8_1_1376 5 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 209 248 (accept_3_2 4 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  209 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 209 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 209 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 2 209 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 209 248 (accept_3_2 1 209 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 209 248)))))))))))))))))))))))))))))))))))))))) (allB_succ' 41 208 248 (Eq.refl
  Bool.true) (allA_of_3_0 41 208 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 42 207 248 (Eq.refl Bool.true)
  (allA_succ_of_accept 41 207 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 41 207 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 207 248 (accept_3_2 40 207 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 207 248 (Polychromatic418967fa.accept_10_9_7_8_1_1184 39 207 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 207 248
  (Polychromatic418967fa.accept_22_16_9_6_1_8804 38 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 207 248 (accept_3_2 37 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 207 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 36 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 207 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 35 207 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 207 248 (accept_3_2 34 207 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 207 248 (Polychromatic418967fa.accept_15_3_12_8_1_738 33 207 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 207 248
  (Polychromatic418967fa.accept_28_4_11_24_1_15030 32 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 207 248 (accept_3_2 31 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 207 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 30 207 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 207 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 29 207 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 207 248 (accept_3_2 28 207 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 207 248 (Polychromatic418967fa.accept_7_6_4_3_1_266
  27 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 207 248
  (Polychromatic418967fa.accept_15_11_12_8_1_739 26 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 207 248 (accept_3_2 25 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 207 248 (Polychromatic418967fa.accept_13_11_12_1_1_2154 24 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 207 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 23 207 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 207 248 (accept_3_2 22 207 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 207 248 (Polychromatic418967fa.accept_13_8_12_1_1_4662 21 207 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 207 248
  (Polychromatic418967fa.accept_7_6_4_3_1_266 20 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 207 248 (accept_3_2 19 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 207 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 18 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 207 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 17 207 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 207 248 (accept_3_2 16 207 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 207 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 15 207 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 207 248
  (Polychromatic418967fa.accept_11_3_9_6_1_105 14 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 207 248 (accept_3_2 13 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 207 248 (Polychromatic418967fa.accept_16_12_15_8_1_4586 12 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 207 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 11 207 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 207 248 (accept_3_2 10 207 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 207 248 (Polychromatic418967fa.accept_10_9_7_8_1_1184 9 207 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 207 248
  (Polychromatic418967fa.accept_7_1_4_3_1_21 8 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 207 248 (accept_3_2 7 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  207 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 6 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 207 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 5 207 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 207 248 (accept_3_2 4 207 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 207 248 (Polychromatic418967fa.accept_11_3_9_6_1_105 3 207 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 207 248
  (Polychromatic418967fa.accept_13_2_12_1_1_343 2 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 207 248 (accept_3_2 1 207 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 207
  248)))))))))))))))))))))))))))))))))))))))))) (allB_succ' 43 206 248 (Eq.refl Bool.true) (allA_succ_of_gcd 42 206 248
  2 21 103 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41
  206 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 41 206 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 40 206 248 2 20 103 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 39 206 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 39 206 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 206 248 2 19 103 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 206 248 (accept_3_2 37 206 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 206 248 2 18 103 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 206 248
  (Polychromatic418967fa.accept_12_11_2_8_1_511 35 206 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 206 248 2 17 103 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 206 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 33 206 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 206 248 2 16 103 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 206 248 (accept_3_2 31 206 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 206 248 2 15 103 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 206 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 29
  206 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 206 248 2 14 103 124
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 206 248
  (Polychromatic418967fa.accept_15_12_11_8_1_1392 27 206 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 26 206 248 2 13 103 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 25 206 248 (accept_3_2 25 206 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 206 248 2 12 103 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 206 248 (Polychromatic418967fa.accept_10_3_6_8_1_1169 23 206 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 206 248 2 11 103 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 206 248
  (Polychromatic418967fa.accept_9_3_8_5_1_65 21 206 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 206 248 2 10 103 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 206 248 (accept_3_2 19 206 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 206 248 2 9 103 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 206 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 17 206 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 206 248 2 8 103 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 206 248
  (Polychromatic418967fa.accept_9_6_8_5_1_837 15 206 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 206 248 2 7 103 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 206 248 (accept_3_2 13 206 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 206 248 2 6 103 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 206 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 11 206 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 206 248 2 5 103 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 206 248
  (Polychromatic418967fa.accept_13_9_11_1_1_1375 9 206 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 206 248 2 4 103 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 7 206 248 (accept_3_2 7 206 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 206 248 2 3 103 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 5 206 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 5 206 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 206 248 2 2 103 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 206 248
  (Polychromatic418967fa.accept_9_3_8_5_1_65 3 206 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 206 248 2 1 103 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 1 206 248 (accept_3_2 1 206 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 206
  248))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 44 205 248 (Eq.refl Bool.true) (allA_of_3_0 44 205 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 45 204 248 (Eq.refl Bool.true) (allA_succ_of_gcd 44 204 248 4 11
  51 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 204 248
  (accept_3_2 43 204 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 204 248 2 21 102 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 204 248
  (Polychromatic418967fa.accept_13_2_9_1_1_67 41 204 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 204 248 4 10 51 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 204 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 39 204 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 204 248 2 19 102 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 204 248 (accept_3_2 37 204 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 204 248 4 9 51 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 204 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 35
  204 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 204 248 2 17 102 124
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 204 248
  (Polychromatic418967fa.accept_7_5_1_3_1_103 33 204 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 204 248 4 8 51 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 31 204 248 (accept_3_2 31 204 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30
  204 248 2 15 102 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 204 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 29 204 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 204 248 4 7 51 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 204 248
  (Polychromatic418967fa.accept_16_11_12_8_1_1592 27 204 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 26 204 248 2 13 102 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 25 204 248 (accept_3_2 25 204 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 204 248 4 6 51 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 204 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 23 204 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 204 248 2 11 102 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 204 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 21
  204 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 204 248 4 5 51 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 204 248 (accept_3_2 19
  204 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 204 248 2 9 102 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 204 248
  (Polychromatic418967fa.accept_9_8_6_5_1_513 17 204 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 204 248 4 4 51 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 15 204 248 (Polychromatic418967fa.accept_13_2_9_1_1_67 15 204 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 204 248 2 7 102 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 204 248 (accept_3_2 13 204 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 12 204 248 4 3 51 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 204 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 11 204 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 204 248 2 5 102 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 204 248
  (Polychromatic418967fa.accept_7_2_1_3_1_102 9 204 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 204 248 4 2 51 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 204 248 (accept_3_2 7 204 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 204
  248 2 3 102 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  204 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 5 204 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 204 248 4 1 51 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 3 204 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 3 204 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 204 248 2 1 102 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 204 248 (accept_3_2 1 204 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 204 248))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 46 203 248
  (Eq.refl Bool.true) (allA_succ_of_accept 45 203 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 203 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 203 248
  (Polychromatic418967fa.accept_13_5_8_1_1_2161 44 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 203 248 (accept_3_2 43 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 203 248 (Polychromatic418967fa.accept_24_18_11_8_1_11715 42 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 41 203 248 (Polychromatic418967fa.accept_10_1_3_8_1_136 41 203 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 203 248 (accept_3_2 40 203 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 203 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 203 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 203 248
  (Polychromatic418967fa.accept_12_2_11_8_1_504 38 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 203 248 (accept_3_2 37 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 203 248 (Polychromatic418967fa.accept_10_6_3_8_1_1660 36 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 203 248 (Polychromatic418967fa.accept_10_5_3_8_1_1165 35 203 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 203 248 (accept_3_2 34 203 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 203 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 203 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 203 248
  (Polychromatic418967fa.accept_11_10_5_6_1_1842 32 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 203 248 (accept_3_2 31 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 203 248 (Polychromatic418967fa.accept_21_9_14_17_1_12039 30 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 29 203 248 (Polychromatic418967fa.accept_16_13_11_8_1_2449 29 203 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 203 248 (accept_3_2 28 203 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 203 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27
  203 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 203 248
  (Polychromatic418967fa.accept_10_6_3_8_1_1660 26 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 203 248 (accept_3_2 25 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 203 248 (Polychromatic418967fa.accept_13_11_8_1_1_3815 24 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 203 248 (Polychromatic418967fa.accept_11_1_5_6_1_397 23 203 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 203 248 (accept_3_2 22 203 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 203 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 203 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 203 248
  (Polychromatic418967fa.accept_13_7_8_1_1_2145 20 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 203 248 (accept_3_2 19 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 203 248 (Polychromatic418967fa.accept_13_5_8_1_1_2161 18 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 203 248 (Polychromatic418967fa.accept_14_3_7_10_1_2146 17 203 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 203 248 (accept_3_2 16 203 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 203 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 203 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 203 248
  (Polychromatic418967fa.accept_12_2_11_8_1_504 14 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 203 248 (accept_3_2 13 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 203 248 (Polychromatic418967fa.accept_11_1_5_6_1_397 12 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 203 248 (Polychromatic418967fa.accept_10_1_3_8_1_136 11 203 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 203 248 (accept_3_2 10 203 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 203 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 203 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 203 248
  (Polychromatic418967fa.accept_18_8_5_14_1_3353 8 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 203 248 (accept_3_2 7 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  203 248 (Polychromatic418967fa.accept_10_6_3_8_1_1660 6 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 203 248 (Polychromatic418967fa.accept_10_5_3_8_1_1165 5 203 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 203 248 (accept_3_2 4 203 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 203 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 203 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 203 248
  (Polychromatic418967fa.accept_12_2_11_8_1_504 2 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 203 248 (accept_3_2 1 203 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 203
  248)))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 47 202 248 (Eq.refl Bool.true) (allA_of_3_0 47 202 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 48 201 248 (Eq.refl Bool.true) (allA_succ_of_accept 47 201 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 47 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 201 248 (accept_3_2 46 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 201 248 (Polychromatic418967fa.accept_18_9_3_14_1_3361 45 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 201 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 44 201 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 201 248 (accept_3_2 43 201 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 201 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 42 201 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 201 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 41 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 201 248 (accept_3_2 40 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 201 248 (Polychromatic418967fa.accept_10_9_1_8_1_755 39 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 201 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 38 201 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 201 248 (accept_3_2 37 201 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 201 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 36 201 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 201 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 35 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 201 248 (accept_3_2 34 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 201 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 33 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 201 248 (Polychromatic418967fa.accept_15_2_6_8_1_754 32 201 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 201 248 (accept_3_2 31 201 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 201 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 30 201 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 201 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 29 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 201 248 (accept_3_2 28 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 201 248 (Polychromatic418967fa.accept_18_9_3_14_1_3361 27 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 201 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 26 201 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 201 248 (accept_3_2 25 201 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 201 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 24 201 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 201 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 23 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 201 248 (accept_3_2 22 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 201 248 (Polychromatic418967fa.accept_13_8_6_1_1_3808 21 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 201 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 20 201 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 201 248 (accept_3_2 19 201 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 201 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 18 201 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 201 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 17 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 201 248 (accept_3_2 16 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 201 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 15 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 201 248 (Polychromatic418967fa.accept_15_14_6_8_1_1410 14 201 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 201 248 (accept_3_2 13 201 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 201 248 (Polychromatic418967fa.accept_14_12_5_10_1_2130 12 201
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 201 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 11 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 201 248 (accept_3_2 10 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  201 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 9 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 201 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 8 201 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 201 248 (accept_3_2 7 201 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 201 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 6 201 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 201 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 5 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 201 248 (accept_3_2 4 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  201 248 (Polychromatic418967fa.accept_10_3_1_8_1_132 3 201 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 201 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 2 201 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 201 248 (accept_3_2 1 201 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 201 248)))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 49 200 248 (Eq.refl
  Bool.true) (allA_succ_of_gcd 48 200 248 8 6 25 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 200 248 (Polychromatic418967fa.accept_13_8_5_1_1_1381 47 200 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 200 248 2 23 100 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 200 248
  (Polychromatic418967fa.accept_13_6_5_1_1_834 45 200 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 200 248 4 11 50 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 200 248 (accept_3_2 43 200 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 200 248 2 21 100 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 200 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 41 200 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 200 248 8 5 25 31 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 200 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 39 200 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 200 248 2 19 100 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 200 248 (accept_3_2 37 200 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 200 248 4 9 50 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 200 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 35 200 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 200 248 2 17 100 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 200 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 33
  200 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 200 248 8 4 25 31 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 200 248 (accept_3_2 31
  200 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 200 248 2 15 100 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 200 248
  (Polychromatic418967fa.accept_7_1_4_3_1_21 29 200 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 200 248 4 7 50 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 200 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 27 200 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 200 248 2 13 100 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 200 248 (accept_3_2 25 200 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 24 200 248 8 3 25 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 200 248 (Polychromatic418967fa.accept_19_4_10_1_1_2776 23 200
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 200 248 2 11 100 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 200 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 21 200 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 200 248 4 5 50 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 200 248 (accept_3_2 19 200 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18
  200 248 2 9 100 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 200 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 17 200 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 200 248 8 2 25 31 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 200 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 15
  200 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 200 248 2 7 100 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 200 248 (accept_3_2 13
  200 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 200 248 4 3 50 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 200 248
  (Polychromatic418967fa.accept_15_11_5_8_1_3157 11 200 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 200 248 2 5 100 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 200 248 (Polychromatic418967fa.accept_13_9_5_1_1_1382 9 200 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 200 248 8 1 25 31 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 200 248 (accept_3_2 7 200 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 6 200 248 2 3 100 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 200 248 (Polychromatic418967fa.accept_17_5_13_10_1_3949 5 200
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 200 248 4 1 50 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 200 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 3 200 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 200 248 2 1 100 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 1 200 248 (accept_3_2 1 200 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 200
  248))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 50 199 248 (Eq.refl Bool.true) (allA_of_3_0 50 199
  248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 51 198 248 (Eq.refl Bool.true) (allA_succ_of_gcd 50 198 248 2
  25 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 198
  248 (accept_3_2 49 198 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 198 248 2 24 99 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 198 248
  (Polychromatic418967fa.accept_7_5_2_3_1_106 47 198 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 198 248 2 23 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 198 248 (Polychromatic418967fa.accept_12_9_6_8_1_518 45 198 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 198 248 2 22 99 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 198 248 (accept_3_2 43 198 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 198 248 2 21 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 198 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 41
  198 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 198 248 2 20 99 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 198 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 39 198 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 198 248 2 19 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 198 248 (accept_3_2 37 198 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 198 248 2 18 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 198 248 (Polychromatic418967fa.accept_15_5_3_8_1_748 35 198 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 198 248 2 17 99 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 198 248
  (Polychromatic418967fa.accept_7_5_2_3_1_106 33 198 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 198 248 2 16 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 198 248 (accept_3_2 31 198 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 198 248 2 15 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 198 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 29 198 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 198 248 2 14 99 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 198 248
  (Polychromatic418967fa.accept_7_6_2_3_1_107 27 198 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 198 248 2 13 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 198 248 (accept_3_2 25 198 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 198 248 2 12 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 198 248 (Polychromatic418967fa.accept_20_3_18_8_1_4859 23 198 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 198 248 2 11 99 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 198 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 21 198 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 198 248 2 10 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 198 248 (accept_3_2 19 198 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 198 248 2 9 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 198 248 (Polychromatic418967fa.accept_13_4_3_1_1_2898 17 198 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 198 248 2 8 99 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 198 248
  (Polychromatic418967fa.accept_7_1_2_3_1_257 15 198 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 198 248 2 7 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 198 248 (accept_3_2 13 198 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 198 248 2 6 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 198 248 (Polychromatic418967fa.accept_13_11_3_1_1_1397 11 198 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 198 248 2 5 99 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 198 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 9 198 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 198 248 2 4 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 198 248 (accept_3_2 7 198 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 198
  248 2 3 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  198 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 5 198 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 198 248 2 2 99 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 198 248 (Polychromatic418967fa.accept_12_3_6_8_1_969 3 198 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 198 248 2 1 99 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 198 248 (accept_3_2 1 198 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 198 248)))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 52 197 248 (Eq.refl Bool.true) (allA_succ_of_accept 51 197 248 (Polychromatic418967fa.accept_6_3_5_2_1_12
  51 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 197 248
  (Polychromatic418967fa.accept_12_2_5_8_1_159 50 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 197 248 (accept_3_2 49 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 197 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 48 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 197 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 47 197 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 197 248 (accept_3_2 46 197 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 197 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 197 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 197 248
  (Polychromatic418967fa.accept_7_2_1_3_1_102 44 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 197 248 (accept_3_2 43 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 197 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 42 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 197 248 (Polychromatic418967fa.accept_21_20_8_17_1_7437 41 197 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 197 248 (accept_3_2 40 197 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 197 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 197 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 197 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 38 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 197 248 (accept_3_2 37 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 197 248 (Polychromatic418967fa.accept_15_6_2_8_1_2223 36 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 197 248 (Polychromatic418967fa.accept_10_5_7_8_1_1176 35 197 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 197 248 (accept_3_2 34 197 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 197 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 197 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 197 248
  (Polychromatic418967fa.accept_7_4_1_3_1_277 32 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 197 248 (accept_3_2 31 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 197 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 30 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 197 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 29 197 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 197 248 (accept_3_2 28 197 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 197 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 197 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 197 248
  (Polychromatic418967fa.accept_7_5_1_3_1_103 26 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 197 248 (accept_3_2 25 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 197 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 24 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 197 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 23 197 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 197 248 (accept_3_2 22 197 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 197 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 197 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 197 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 20 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 197 248 (accept_3_2 19 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 197 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 18 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 197 248 (Polychromatic418967fa.accept_22_17_21_6_1_15029 17 197 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 197 248 (accept_3_2 16 197 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 197 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 197 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 197 248
  (Polychromatic418967fa.accept_12_2_5_8_1_159 14 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 197 248 (accept_3_2 13 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 197 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 12 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 197 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 11 197 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 197 248 (accept_3_2 10 197 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 197 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 197 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 197 248
  (Polychromatic418967fa.accept_19_8_7_1_1_6801 8 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 197 248 (accept_3_2 7 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  197 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 6 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 197 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 5 197 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 197 248 (accept_3_2 4 197 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 197 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 197 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 197 248
  (Polychromatic418967fa.accept_7_2_1_3_1_102 2 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 197 248 (accept_3_2 1 197 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 197
  248)))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 53 196 248 (Eq.refl Bool.true) (allA_of_3_0 53 196
  248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 54 195 248 (Eq.refl Bool.true) (allA_succ_of_accept 53 195
  248 (Polychromatic418967fa.accept_6_5_3_2_1_68 53 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 195 248 (accept_3_2 52 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 195 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 51 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 195 248 (Polychromatic418967fa.accept_19_12_5_1_1_11093 50 195 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 195 248 (accept_3_2 49 195 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 195 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 48 195 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 195 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 47 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 195 248 (accept_3_2 46 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 195 248 (Polychromatic418967fa.accept_14_3_13_10_1_761 45 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 195 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 44 195 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 195 248 (accept_3_2 43 195 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 195 248 (Polychromatic418967fa.accept_10_2_5_8_1_139 42 195 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 195 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 41 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 195 248 (accept_3_2 40 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 195 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 39 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 195 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 38 195 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 195 248 (accept_3_2 37 195 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 195 248 (Polychromatic418967fa.accept_11_3_8_6_1_788 36 195 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 195 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 35 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 195 248 (accept_3_2 34 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 195 248 (Polychromatic418967fa.accept_10_3_5_8_1_1132 33 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 195 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 32 195 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 195 248 (accept_3_2 31 195 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 195 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 30 195 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 195 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 29 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 195 248 (accept_3_2 28 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 195 248 (Polychromatic418967fa.accept_10_7_5_8_1_1167 27 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 195 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 26 195 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 195 248 (accept_3_2 25 195 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 195 248 (Polychromatic418967fa.accept_22_2_19_6_1_5421 24 195 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 195 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 23 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 195 248 (accept_3_2 22 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 195 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 21 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 195 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 20 195 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 195 248 (accept_3_2 19 195 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 195 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 18 195 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 195 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 17 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 195 248 (accept_3_2 16 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 195 248 (Polychromatic418967fa.accept_17_15_8_10_1_2886 15 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 195 248 (Polychromatic418967fa.accept_11_3_8_6_1_788 14 195 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 195 248 (accept_3_2 13 195 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 195 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 12 195 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 195 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 11 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 195 248 (accept_3_2 10 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  195 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 9 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 195 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 8 195 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 195 248 (accept_3_2 7 195 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 195 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 6 195 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 195 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 5 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 195 248 (accept_3_2 4 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  195 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 3 195 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 195 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 2 195 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 195 248 (accept_3_2 1 195 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 195 248)))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 55 194 248
  (Eq.refl Bool.true) (allA_succ_of_gcd 54 194 248 2 27 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 194 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 53 194 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 194 248 2 26 97 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 194 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 51 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 194 248 2 25 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 194 248 (accept_3_2 49 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 194 248 2 24 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 194 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 47 194 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 194 248 2 23 97 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 194 248
  (Polychromatic418967fa.accept_11_1_7_6_1_378 45 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 194 248 2 22 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 194 248 (accept_3_2 43 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 194 248 2 21 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 194 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 41 194 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 194 248 2 20 97 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 194 248
  (Polychromatic418967fa.accept_10_9_4_8_1_741 39 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 194 248 2 19 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 194 248 (accept_3_2 37 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 194 248 2 18 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 194 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 35 194 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 194 248 2 17 97 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 194 248
  (Polychromatic418967fa.accept_14_5_12_10_1_2985 33 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 32 194 248 2 16 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 31 194 248 (accept_3_2 31 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 194 248 2 15 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 194 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 29 194 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 194 248 2 14 97 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 194 248
  (Polychromatic418967fa.accept_24_3_2_8_1_4572 27 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 194 248 2 13 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 194 248 (accept_3_2 25 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 194 248 2 12 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 194 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 23 194 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 194 248 2 11 97 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 194 248
  (Polychromatic418967fa.accept_13_8_12_1_1_4662 21 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 194 248 2 10 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 194 248 (accept_3_2 19 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 194 248 2 9 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 194 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 17 194 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 194 248 2 8 97 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 194 248
  (Polychromatic418967fa.accept_7_1_5_3_1_268 15 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 194 248 2 7 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 194 248 (accept_3_2 13 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 194 248 2 6 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 194 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 11 194 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 194 248 2 5 97 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 194 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 9 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 194 248 2 4 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 194 248 (accept_3_2 7 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 194
  248 2 3 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  194 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 5 194 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 194 248 2 2 97 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 194 248 (Polychromatic418967fa.accept_17_3_7_10_1_3948 3 194 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 194 248 2 1 97 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 194 248 (accept_3_2 1 194 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 194 248)))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 56 193 248 (Eq.refl Bool.true) (allA_of_3_0 56 193 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 57 192 248 (Eq.refl Bool.true) (allA_succ_of_gcd 56 192 248 8 7 24 31 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 192 248 (accept_3_2 55 192 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 192 248 2 27 96 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 192 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 53
  192 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 192 248 4 13 48 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 192 248
  (Polychromatic418967fa.accept_9_6_3_5_1_240 51 192 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 192 248 2 25 96 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 192 248 (accept_3_2 49 192 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 192 248 8 6 24 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 192 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 47 192 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 192 248 2 23 96 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 192 248 (Polychromatic418967fa.accept_10_5_2_8_1_135
  45 192 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 192 248 4 11 48 62
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 192 248
  (accept_3_2 43 192 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 192 248 2 21 96 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 192 248
  (Polychromatic418967fa.accept_15_11_12_8_1_739 41 192 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 192 248 8 5 24 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 39 192 248 (Polychromatic418967fa.accept_18_3_12_14_1_2232 39 192 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 192 248 2 19 96 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 192 248 (accept_3_2 37 192 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 192 248 4 9 48 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 192 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 35
  192 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 192 248 2 17 96 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 192 248
  (Polychromatic418967fa.accept_9_6_3_5_1_240 33 192 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 192 248 8 4 24 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 31 192 248 (accept_3_2 31 192 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30
  192 248 2 15 96 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 192 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 29 192 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 192 248 4 7 48 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 192 248 (Polychromatic418967fa.accept_19_8_2_1_1_4053
  27 192 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 192 248 2 13 96 124
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 192 248
  (accept_3_2 25 192 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 192 248 8 3 24 31 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 192 248
  (Polychromatic418967fa.accept_11_1_5_6_1_397 23 192 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 192 248 2 11 96 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 192 248 (Polychromatic418967fa.accept_11_10_5_6_1_1842 21 192 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 192 248 4 5 48 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 192 248 (accept_3_2 19 192 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 192 248 2 9 96 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 192 248
  (Polychromatic418967fa.accept_9_8_3_5_1_241 17 192 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 192 248 8 2 24 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 15 192 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 15 192 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 192 248 2 7 96 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 192 248 (accept_3_2 13 192 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 12 192 248 4 3 48 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 192 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 11 192 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 192 248 2 5 96 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 192 248
  (Polychromatic418967fa.accept_13_9_10_1_1_1389 9 192 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 192 248 8 1 24 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 192 248 (accept_3_2 7 192 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 192
  248 2 3 96 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  192 248 (Polychromatic418967fa.accept_10_5_2_8_1_135 5 192 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 192 248 4 1 48 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 3 192 248 (Polychromatic418967fa.accept_15_3_12_8_1_738 3 192 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 192 248 2 1 96 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 192 248 (accept_3_2 1 192 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 192 248))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  58 191 248 (Eq.refl Bool.true) (allA_succ_of_accept 57 191 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 191 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 191 248
  (Polychromatic418967fa.accept_18_2_11_14_1_69 56 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 191 248 (accept_3_2 55 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 191 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 54 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 191 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 53 191 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 191 248 (accept_3_2 52 191 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 191 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 51 191 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 191 248
  (Polychromatic418967fa.accept_7_1_2_3_1_257 50 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 191 248 (accept_3_2 49 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 191 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 48 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 191 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 47 191 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 191 248 (accept_3_2 46 191 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 191 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 191 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 191 248
  (Polychromatic418967fa.accept_9_8_2_5_1_237 44 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 191 248 (accept_3_2 43 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 191 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 42 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 191 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 41 191 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 191 248 (accept_3_2 40 191 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 191 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 191 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 191 248
  (Polychromatic418967fa.accept_12_2_11_8_1_504 38 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 191 248 (accept_3_2 37 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 191 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 36 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 191 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 35 191 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 191 248 (accept_3_2 34 191 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 191 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 191 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 191 248
  (Polychromatic418967fa.accept_13_6_9_1_1_5604 32 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 191 248 (accept_3_2 31 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 191 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 30 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 191 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 29 191 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 191 248 (accept_3_2 28 191 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 191 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 191 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 191 248
  (Polychromatic418967fa.accept_7_5_2_3_1_106 26 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 191 248 (accept_3_2 25 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 191 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 24 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 191 248 (Polychromatic418967fa.accept_10_3_1_8_1_132 23 191 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 191 248 (accept_3_2 22 191 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 191 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 191 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 191 248
  (Polychromatic418967fa.accept_7_6_2_3_1_107 20 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 191 248 (accept_3_2 19 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 191 248 (Polychromatic418967fa.accept_13_5_9_1_1_1405 18 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 191 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 17 191 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 191 248 (accept_3_2 16 191 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 191 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 191 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 191 248
  (Polychromatic418967fa.accept_12_2_11_8_1_504 14 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 191 248 (accept_3_2 13 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 191 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 12 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 191 248 (Polychromatic418967fa.accept_13_11_9_1_1_1407 11 191 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 191 248 (accept_3_2 10 191 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 191 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 191 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 191 248
  (Polychromatic418967fa.accept_7_1_2_3_1_257 8 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 191 248 (accept_3_2 7 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  191 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 6 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 191 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 5 191 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 191 248 (accept_3_2 4 191 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 191 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 191 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 191 248
  (Polychromatic418967fa.accept_11_2_4_6_1_2412 2 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 191 248 (accept_3_2 1 191 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 191
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 59 190 248 (Eq.refl Bool.true) (allA_of_3_0
  59 190 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 60 189 248 (Eq.refl Bool.true) (allA_succ_of_accept 59
  189 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 59 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 189 248 (accept_3_2 58 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 189 248 (Polychromatic418967fa.accept_10_7_9_8_1_1135 57 189 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 189 248 (Polychromatic418967fa.accept_23_10_5_18_1_6774 56 189
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 189 248 (accept_3_2 55 189
  248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 189 248
  (Polychromatic418967fa.accept_10_4_9_8_1_125 54 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 189 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 53 189 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 189 248 (accept_3_2 52 189 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 189 248 (Polychromatic418967fa.accept_10_1_9_8_1_123 51 189 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 189 248
  (Polychromatic418967fa.accept_13_11_7_1_1_1386 50 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 189 248 (accept_3_2 49 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 189 248 (Polychromatic418967fa.accept_11_4_2_6_1_389 48 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 189 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 47 189 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 189 248 (accept_3_2 46 189 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 189 248 (Polychromatic418967fa.accept_13_6_7_1_1_335 45 189 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 189 248
  (Polychromatic418967fa.accept_10_4_9_8_1_125 44 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 189 248 (accept_3_2 43 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 189 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 42 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 189 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 41 189 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 189 248 (accept_3_2 40 189 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 189 248 (Polychromatic418967fa.accept_14_11_7_10_1_4852 39 189 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 189 248
  (Polychromatic418967fa.accept_22_16_13_6_1_10488 38 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 189 248 (accept_3_2 37 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 189 248 (Polychromatic418967fa.accept_16_4_13_8_1_3424 36 189 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 189 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 35 189 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 189 248 (accept_3_2 34 189 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 189 248 (Polychromatic418967fa.accept_15_3_9_8_1_3164
  33 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 189 248
  (Polychromatic418967fa.accept_13_6_7_1_1_335 32 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 189 248 (accept_3_2 31 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 189 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 30 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 189 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 29 189 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 189 248 (accept_3_2 28 189 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 189 248 (Polychromatic418967fa.accept_10_7_9_8_1_1135 27 189 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 189 248
  (Polychromatic418967fa.accept_11_4_2_6_1_389 26 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 189 248 (accept_3_2 25 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 189 248 (Polychromatic418967fa.accept_10_4_9_8_1_125 24 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 189 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 23 189 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 189 248 (accept_3_2 22 189 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 189 248 (Polychromatic418967fa.accept_10_1_9_8_1_123 21 189 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 189 248
  (Polychromatic418967fa.accept_16_4_13_8_1_3424 20 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 189 248 (accept_3_2 19 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 189 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 18 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 189 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 17 189 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 189 248 (accept_3_2 16 189 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 189 248 (Polychromatic418967fa.accept_11_4_2_6_1_389 15 189 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 189 248
  (Polychromatic418967fa.accept_10_4_9_8_1_125 14 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 189 248 (accept_3_2 13 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 189 248 (Polychromatic418967fa.accept_16_12_13_8_1_2409 12 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 189 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 11 189 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 189 248 (accept_3_2 10 189 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 189 248 (Polychromatic418967fa.accept_22_9_13_6_1_15028 9 189 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 189 248
  (Polychromatic418967fa.accept_13_8_7_1_1_1385 8 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 189 248 (accept_3_2 7 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  189 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 6 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 189 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 5 189 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 189 248 (accept_3_2 4 189 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 189 248 (Polychromatic418967fa.accept_13_3_7_1_1_334 3 189 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 189 248
  (Polychromatic418967fa.accept_15_2_9_8_1_736 2 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 189 248 (accept_3_2 1 189 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 189
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 61 188 248 (Eq.refl Bool.true)
  (allA_succ_of_gcd 60 188 248 4 15 47 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 188 248 (Polychromatic418967fa.accept_13_7_6_1_1_368 59 188 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 188 248 2 29 94 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 188 248
  (Polychromatic418967fa.accept_9_3_8_5_1_65 57 188 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 188 248 4 14 47 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 188 248 (accept_3_2 55 188 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 188 248 2 27 94 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 188 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 53 188 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 188 248 4 13 47 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 188 248
  (Polychromatic418967fa.accept_7_2_6_3_1_100 51 188 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 188 248 2 25 94 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 188 248 (accept_3_2 49 188 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 188 248 4 12 47 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 188 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 47 188 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 188 248 2 23 94 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 188 248
  (Polychromatic418967fa.accept_14_3_6_10_1_752 45 188 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 188 248 4 11 47 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 188 248 (accept_3_2 43 188 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 188 248 2 21 94 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 188 248 (Polychromatic418967fa.accept_13_2_6_1_1_3807 41 188 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 188 248 4 10 47 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 188 248
  (Polychromatic418967fa.accept_7_4_6_3_1_271 39 188 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 188 248 2 19 94 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 188 248 (accept_3_2 37 188 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 188 248 4 9 47 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 188 248 (Polychromatic418967fa.accept_13_9_6_1_1_2902 35 188 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 188 248 2 17 94 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 188 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 33
  188 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 188 248 4 8 47 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 188 248 (accept_3_2 31
  188 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 188 248 2 15 94 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 188 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 29 188 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 188 248 4 7 47 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 188 248 (Polychromatic418967fa.accept_11_5_1_6_1_774 27 188 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 188 248 2 13 94 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 188 248 (accept_3_2 25 188 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 24 188 248 4 6 47 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 188 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 23 188 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 188 248 2 11 94 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 188 248
  (Polychromatic418967fa.accept_9_3_8_5_1_65 21 188 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 188 248 4 5 47 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 188 248 (accept_3_2 19 188 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18
  188 248 2 9 94 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 188 248 (Polychromatic418967fa.accept_14_3_6_10_1_752 17 188 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 188 248 4 4 47 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 188 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 15
  188 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 188 248 2 7 94 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 188 248 (accept_3_2 13
  188 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 188 248 4 3 47 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 188 248
  (Polychromatic418967fa.accept_7_4_6_3_1_271 11 188 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 188 248 2 5 94 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 188 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 9 188 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 188 248 4 2 47 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 188 248 (accept_3_2 7 188 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 6 188 248 2 3 94 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 188 248 (Polychromatic418967fa.accept_11_5_1_6_1_774 5 188 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 188 248 4 1 47 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 188 248
  (Polychromatic418967fa.accept_9_3_8_5_1_65 3 188 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 188 248 2 1 94 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 188 248 (accept_3_2 1 188 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 188
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 62 187 248 (Eq.refl Bool.true)
  (allA_of_3_0 62 187 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 63 186 248 (Eq.refl Bool.true)
  (allA_succ_of_gcd 62 186 248 62 1 3 4 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 61 186 248 (accept_3_2 61 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60
  186 248 2 30 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 186 248 (Polychromatic418967fa.accept_15_14_6_8_1_1410 59 186 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 186 248 2 29 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 186 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 57
  186 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 186 248 2 28 93 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 186 248 (accept_3_2 55
  186 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 186 248 2 27 93 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 186 248
  (Polychromatic418967fa.accept_9_8_6_5_1_513 53 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 186 248 2 26 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 186 248 (Polychromatic418967fa.accept_12_3_6_8_1_969 51 186 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 186 248 2 25 93 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 186 248 (accept_3_2 49 186 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 186 248 2 24 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 186 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 47
  186 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 186 248 2 23 93 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 186 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 45 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 186 248 2 22 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 186 248 (accept_3_2 43 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 186 248 2 21 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 186 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 41 186 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 186 248 2 20 93 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 186 248
  (Polychromatic418967fa.accept_9_3_6_5_1_63 39 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 186 248 2 19 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 186 248 (accept_3_2 37 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 186 248 2 18 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 186 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 35 186 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 186 248 2 17 93 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 186 248
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 33 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 186 248 2 16 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 31 186 248 31 1 6 8 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 30 186 248 2 15 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 186 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 29 186 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 186 248 2 14 93 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 186 248
  (Polychromatic418967fa.accept_7_6_4_3_1_266 27 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 186 248 2 13 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 186 248 (accept_3_2 25 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 186 248 2 12 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 186 248 (Polychromatic418967fa.accept_10_3_6_8_1_1169 23 186 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 186 248 2 11 93 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 186 248
  (Polychromatic418967fa.accept_9_3_6_5_1_63 21 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 186 248 2 10 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 186 248 (accept_3_2 19 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 186 248 2 9 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 186 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 17 186 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 186 248 2 8 93 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 186 248
  (Polychromatic418967fa.accept_7_1_4_3_1_21 15 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 186 248 2 7 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 186 248 (accept_3_2 13 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 186 248 2 6 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 186 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 11 186 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 186 248 2 5 93 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 186 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 9 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 186 248 2 4 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 186 248 (accept_3_2 7 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 186
  248 2 3 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  186 248 (Polychromatic418967fa.accept_11_5_10_6_1_793 5 186 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 186 248 2 2 93 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 186 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 3 186 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 186 248 2 1 93 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 186 248 (accept_3_2 1 186 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 186
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 64 185 248 (Eq.refl Bool.true)
  (allA_succ_of_accept 63 185 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 185 248 (Polychromatic418967fa.accept_10_2_5_8_1_139 62 185
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 185 248 (accept_3_2 61 185
  248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 185 248
  (Polychromatic418967fa.accept_16_12_9_8_1_2508 60 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 185 248 (Polychromatic418967fa.accept_13_7_3_1_1_814 59 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 185 248 (accept_3_2 58 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 185 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 185 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 185 248 (Polychromatic418967fa.accept_13_4_3_1_1_2898
  56 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 185 248 (accept_3_2 55
  185 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 185 248
  (Polychromatic418967fa.accept_13_2_3_1_1_3823 54 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 185 248 (Polychromatic418967fa.accept_10_3_5_8_1_1132 53 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 185 248 (accept_3_2 52 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 185 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 51 185 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 185 248 (Polychromatic418967fa.accept_12_2_5_8_1_159
  50 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 185 248 (accept_3_2 49
  185 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 185 248
  (Polychromatic418967fa.accept_14_6_3_10_1_3905 48 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 185 248 (Polychromatic418967fa.accept_10_7_5_8_1_1167 47 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 185 248 (accept_3_2 46 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 185 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 185 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 185 248 (Polychromatic418967fa.accept_13_5_3_1_1_1398
  44 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 185 248 (accept_3_2 43
  185 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 185 248
  (Polychromatic418967fa.accept_10_2_5_8_1_139 42 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 185 248 (Polychromatic418967fa.accept_13_2_3_1_1_3823 41 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 185 248 (accept_3_2 40 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 185 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 185 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 185 248 (Polychromatic418967fa.accept_12_2_5_8_1_159
  38 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 185 248 (accept_3_2 37
  185 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 185 248
  (Polychromatic418967fa.accept_11_3_9_6_1_105 36 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 185 248 (Polychromatic418967fa.accept_14_7_3_10_1_1364 35 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 185 248 (accept_3_2 34 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 185 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 185 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 185 248 (Polychromatic418967fa.accept_10_2_5_8_1_139
  32 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 185 248 (accept_3_2 31
  185 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 185 248
  (Polychromatic418967fa.accept_13_4_3_1_1_2898 30 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 185 248 (Polychromatic418967fa.accept_15_14_5_8_1_3175 29 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 185 248 (accept_3_2 28 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 185 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 185 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 185 248 (Polychromatic418967fa.accept_12_2_5_8_1_159
  26 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 185 248 (accept_3_2 25
  185 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 185 248
  (Polychromatic418967fa.accept_13_11_3_1_1_1397 24 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 185 248 (Polychromatic418967fa.accept_10_3_5_8_1_1132 23 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 185 248 (accept_3_2 22 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 185 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 185 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 185 248 (Polychromatic418967fa.accept_13_7_3_1_1_814
  20 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 185 248 (accept_3_2 19
  185 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 185 248
  (Polychromatic418967fa.accept_13_5_3_1_1_1398 18 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 185 248 (Polychromatic418967fa.accept_10_7_5_8_1_1167 17 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 185 248 (accept_3_2 16 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 185 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 185 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 185 248 (Polychromatic418967fa.accept_11_3_9_6_1_105
  14 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 185 248 (accept_3_2 13
  185 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 185 248
  (Polychromatic418967fa.accept_10_2_5_8_1_139 12 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 185 248 (Polychromatic418967fa.accept_13_11_3_1_1_1397 11 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 185 248 (accept_3_2 10 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 185 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 185 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 185 248
  (Polychromatic418967fa.accept_17_8_15_10_1_10367 8 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 7 185 248 (accept_3_2 7 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 185 248 (Polychromatic418967fa.accept_13_6_3_1_1_1413 6 185 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 185 248 (Polychromatic418967fa.accept_13_5_3_1_1_1398 5 185 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 185 248 (accept_3_2 4 185 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 185 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3
  185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 185 248
  (Polychromatic418967fa.accept_10_2_5_8_1_139 2 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 185 248 (accept_3_2 1 185 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 185
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 65 184 248 (Eq.refl Bool.true)
  (allA_of_3_0 65 184 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 66 183 248 (Eq.refl Bool.true)
  (allA_succ_of_accept 65 183 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 65 183 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 183 248 (accept_3_2 64 183 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 183 248 (Polychromatic418967fa.accept_16_15_7_8_1_8189 63 183 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 183 248
  (Polychromatic418967fa.accept_9_8_3_5_1_241 62 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 183 248 (accept_3_2 61 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 183 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 60 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 183 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 59 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 183 248 (accept_3_2 58 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 183 248 (Polychromatic418967fa.accept_15_12_3_8_1_5245 57 183 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 183 248
  (Polychromatic418967fa.accept_9_2_3_5_1_60 56 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 183 248 (accept_3_2 55 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 183 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 54 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 183 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 53 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 183 248 (accept_3_2 52 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 183 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 51 183 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 183 248
  (Polychromatic418967fa.accept_15_5_3_8_1_748 50 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 183 248 (accept_3_2 49 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 183 248 (Polychromatic418967fa.accept_17_14_13_10_1_3936 48 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 47 183 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 47 183 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 183 248 (accept_3_2 46 183 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 183 248 (Polychromatic418967fa.accept_10_5_3_8_1_1165 45 183
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 183 248
  (Polychromatic418967fa.accept_7_2_1_3_1_102 44 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 183 248 (accept_3_2 43 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 183 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 42 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 183 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 41 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 183 248 (accept_3_2 40 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 183 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 39 183 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 183 248
  (Polychromatic418967fa.accept_9_2_3_5_1_60 38 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 183 248 (accept_3_2 37 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 183 248 (Polychromatic418967fa.accept_10_6_3_8_1_1660 36 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 183 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 35 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 183 248 (accept_3_2 34 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 183 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 33 183 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 183 248
  (Polychromatic418967fa.accept_7_4_1_3_1_277 32 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 183 248 (accept_3_2 31 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 183 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 30 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 183 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 29 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 183 248 (accept_3_2 28 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 183 248 (Polychromatic418967fa.accept_15_12_3_8_1_5245 27 183 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 183 248
  (Polychromatic418967fa.accept_7_5_1_3_1_103 26 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 183 248 (accept_3_2 25 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 183 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 24 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 183 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 23 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 183 248 (accept_3_2 22 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 183 248 (Polychromatic418967fa.accept_10_1_3_8_1_136 21 183 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 183 248
  (Polychromatic418967fa.accept_9_2_3_5_1_60 20 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 183 248 (accept_3_2 19 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 183 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 18 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 183 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 17 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 183 248 (accept_3_2 16 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 183 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 15 183 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 183 248
  (Polychromatic418967fa.accept_17_14_13_10_1_3936 14 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 183 248 (accept_3_2 13 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 183 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 12 183 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 183 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 11 183 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 183 248 (accept_3_2 10 183 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 183 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 9
  183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 183 248
  (Polychromatic418967fa.accept_9_8_3_5_1_241 8 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 183 248 (accept_3_2 7 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  183 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 6 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 183 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 5 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 183 248 (accept_3_2 4 183 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 183 248 (Polychromatic418967fa.accept_17_3_13_10_1_3935 3 183 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 183 248
  (Polychromatic418967fa.accept_7_2_1_3_1_102 2 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 183 248 (accept_3_2 1 183 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 183
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 67 182 248 (Eq.refl Bool.true)
  (allA_succ_of_gcd 66 182 248 2 33 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 182 248 (Polychromatic418967fa.accept_10_5_2_8_1_135 65 182 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 182 248 2 32 91 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 182 248
  (Polychromatic418967fa.accept_19_6_11_1_1_6815 63 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 182 248 2 31 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 182 248 (accept_3_2 61 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 182 248 2 30 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 182 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 59 182 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 182 248 2 29 91 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 182 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 57 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 182 248 2 28 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 182 248 (accept_3_2 55 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 182 248 2 27 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 182 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 53 182 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 182 248 2 26 91 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 182 248
  (Polychromatic418967fa.accept_9_6_2_5_1_506 51 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 182 248 2 25 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 182 248 (accept_3_2 49 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 182 248 2 24 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 182 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 47 182 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 182 248 2 23 91 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 182 248
  (Polychromatic418967fa.accept_10_5_2_8_1_135 45 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 182 248 2 22 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 182 248 (accept_3_2 43 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 182 248 2 21 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 182 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 41 182 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 182 248 2 20 91 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 182 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 39 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 182 248 2 19 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 182 248 (accept_3_2 37 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 182 248 2 18 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 182 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 35 182 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 182 248 2 17 91 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 182 248
  (Polychromatic418967fa.accept_9_6_2_5_1_506 33 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 182 248 2 16 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 182 248 (accept_3_2 31 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 182 248 2 15 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 182 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 29 182 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 182 248 2 14 91 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 182 248
  (Polychromatic418967fa.accept_19_8_11_1_1_8320 27 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 182 248 2 13 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 182 248 (accept_3_2 25 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 182 248 2 12 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 182 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 23 182 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 182 248 2 11 91 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 182 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 21 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 182 248 2 10 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 182 248 (accept_3_2 19 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 182 248 2 9 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 182 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 17 182 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 182 248 2 8 91 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 182 248
  (Polychromatic418967fa.accept_9_6_2_5_1_506 15 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 182 248 2 7 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 182 248 (accept_3_2 13 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 182 248 2 6 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 182 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 11 182 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 182 248 2 5 91 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 182 248
  (Polychromatic418967fa.accept_15_9_2_8_1_1379 9 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 182 248 2 4 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 182 248 (accept_3_2 7 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 182
  248 2 3 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  182 248 (Polychromatic418967fa.accept_10_5_2_8_1_135 5 182 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 182 248 2 2 91 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 182 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 3 182 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 182 248 2 1 91 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 182 248 (accept_3_2 1 182 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 182
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 68 181 248 (Eq.refl Bool.true)
  (allA_of_3_0 68 181 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 69 180 248 (Eq.refl Bool.true)
  (allA_succ_of_gcd 68 180 248 4 17 45 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 180 248 (accept_3_2 67 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 180 248 2 33 90 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 180 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 65 180 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 180 248 4 16 45 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 180 248
  (Polychromatic418967fa.accept_16_15_4_8_1_1562 63 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 180 248 2 31 90 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 180 248 (accept_3_2 61 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 180 248 4 15 45 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 180 248 (Polychromatic418967fa.accept_13_7_11_1_1_2903 59 180 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 180 248 2 29 90 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 180 248
  (Polychromatic418967fa.accept_7_1_5_3_1_268 57 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 180 248 4 14 45 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 180 248 (accept_3_2 55 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 180 248 2 27 90 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 180 248 (Polychromatic418967fa.accept_16_5_4_8_1_1560 53 180 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 180 248 4 13 45 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 180 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 51 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 180 248 2 25 90 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 180 248 (accept_3_2 49 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 180 248 4 12 45 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 180 248 (Polychromatic418967fa.accept_13_8_11_1_1_3789 47 180 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 180 248 2 23 90 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 180 248
  (Polychromatic418967fa.accept_16_13_4_8_1_4557 45 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 180 248 4 11 45 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 180 248 (accept_3_2 43 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 180 248 2 21 90 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 180 248 (Polychromatic418967fa.accept_16_9_4_8_1_2533 41 180 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 180 248 4 10 45 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 180 248
  (Polychromatic418967fa.accept_16_7_4_8_1_2487 39 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 180 248 2 19 90 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 180 248 (accept_3_2 37 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 180 248 4 9 45 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 180 248 (Polychromatic418967fa.accept_11_2_4_6_1_2412 35 180 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 180 248 2 17 90 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 180 248 (Polychromatic418967fa.accept_13_7_11_1_1_2903
  33 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 180 248 4 8 45 62
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 180 248
  (accept_3_2 31 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 180 248 2 15 90 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 180 248
  (Polychromatic418967fa.accept_7_1_5_3_1_268 29 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 180 248 4 7 45 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 180 248 (Polychromatic418967fa.accept_16_11_4_8_1_3435 27 180 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 180 248 2 13 90 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 180 248 (accept_3_2 25 180 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 24 180 248 4 6 45 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 180 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 23 180 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 180 248 2 11 90 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 180 248
  (Polychromatic418967fa.accept_13_8_11_1_1_3789 21 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 180 248 4 5 45 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 180 248 (accept_3_2 19 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18
  180 248 2 9 90 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 180 248 (Polychromatic418967fa.accept_16_1_4_8_1_3434 17 180 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 180 248 4 4 45 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 180 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 15
  180 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 180 248 2 7 90 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 180 248 (accept_3_2 13
  180 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 180 248 4 3 45 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 180 248
  (Polychromatic418967fa.accept_16_11_4_8_1_3435 11 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 180 248 2 5 90 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 180 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 9 180 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 180 248 4 2 45 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 180 248 (accept_3_2 7 180 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 6 180 248 2 3 90 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 180 248 (Polychromatic418967fa.accept_14_5_12_10_1_2985 5 180
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 180 248 4 1 45 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 180 248
  (Polychromatic418967fa.accept_13_3_11_1_1_2122 3 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 180 248 2 1 90 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 180 248 (accept_3_2 1 180 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 180
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 70 179 248 (Eq.refl Bool.true)
  (allA_succ_of_accept 69 179 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 69 179 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 179 248 (Polychromatic418967fa.accept_16_4_3_8_1_2486 68 179
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 179 248 (accept_3_2 67 179
  248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 179 248
  (Polychromatic418967fa.accept_9_3_8_5_1_65 66 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 179 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 65 179 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 179 248 (accept_3_2 64 179 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 179 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 179 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 179 248 (Polychromatic418967fa.accept_7_6_4_3_1_266
  62 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 179 248 (accept_3_2 61
  179 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 179 248
  (Polychromatic418967fa.accept_9_6_8_5_1_837 60 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 179 248 (Polychromatic418967fa.accept_16_11_3_8_1_4597 59 179 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 179 248 (accept_3_2 58 179 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 179 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 179 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 179 248 (Polychromatic418967fa.accept_9_2_8_5_1_228
  56 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 179 248 (accept_3_2 55
  179 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 179 248
  (Polychromatic418967fa.accept_10_4_9_8_1_125 54 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 179 248 (Polychromatic418967fa.accept_11_9_3_6_1_797 53 179 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 179 248 (accept_3_2 52 179 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 179 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 51 179 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 179 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 50
  179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 179 248 (accept_3_2 49
  179 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 179 248
  (Polychromatic418967fa.accept_7_6_4_3_1_266 48 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 179 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 47 179 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 179 248 (accept_3_2 46 179 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 179 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 179 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 179 248 (Polychromatic418967fa.accept_10_4_9_8_1_125
  44 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 179 248 (accept_3_2 43
  179 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 179 248
  (Polychromatic418967fa.accept_9_6_8_5_1_837 42 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 179 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 41 179 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 179 248 (accept_3_2 40 179 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 179 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 179 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 179 248 (Polychromatic418967fa.accept_9_2_8_5_1_228
  38 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 179 248 (accept_3_2 37
  179 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 179 248
  (Polychromatic418967fa.accept_7_1_4_3_1_21 36 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 179 248 (Polychromatic418967fa.accept_13_9_10_1_1_1389 35 179 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 179 248 (accept_3_2 34 179 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 179 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 179 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 179 248
  (Polychromatic418967fa.accept_19_13_8_1_1_8290 32 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 179 248 (accept_3_2 31 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 179 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 30 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 179 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 29 179 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 179 248 (accept_3_2 28 179 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 179 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 179 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 179 248
  (Polychromatic418967fa.accept_12_2_11_8_1_504 26 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 179 248 (accept_3_2 25 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 179 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 24 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 179 248 (Polychromatic418967fa.accept_21_2_11_17_1_4395 23 179 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 179 248 (accept_3_2 22 179 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 179 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 179 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 179 248
  (Polychromatic418967fa.accept_7_6_4_3_1_266 20 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 179 248 (accept_3_2 19 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 179 248 (Polychromatic418967fa.accept_17_1_9_10_1_1864 18 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 179 248 (Polychromatic418967fa.accept_10_7_9_8_1_1135 17 179 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 179 248 (accept_3_2 16 179 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 179 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 179 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 179 248
  (Polychromatic418967fa.accept_10_4_9_8_1_125 14 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 179 248 (accept_3_2 13 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 179 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 12 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 179 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 11 179 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 179 248 (accept_3_2 10 179 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 179 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 179 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 179 248
  (Polychromatic418967fa.accept_7_1_4_3_1_21 8 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 179 248 (accept_3_2 7 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  179 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 6 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 179 248 (Polychromatic418967fa.accept_15_5_14_8_1_1376 5 179 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 179 248 (accept_3_2 4 179 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 179 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 179 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 179 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 2 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 179 248 (accept_3_2 1 179 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 179
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 71 178 248 (Eq.refl Bool.true)
  (allA_of_3_0 71 178 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 72 177 248 (Eq.refl Bool.true)
  (allA_succ_of_accept 71 177 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 71 177 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 177 248 (accept_3_2 70 177 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 177 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 69 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 177 248 (Polychromatic418967fa.accept_7_5_2_3_1_106
  68 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 177 248 (accept_3_2 67
  177 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 177 248
  (Polychromatic418967fa.accept_9_3_6_5_1_63 66 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 177 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 65 177 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 177 248 (accept_3_2 64 177 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 177 248 (Polychromatic418967fa.accept_13_11_8_1_1_3815 63 177 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 177 248
  (Polychromatic418967fa.accept_7_6_2_3_1_107 62 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 177 248 (accept_3_2 61 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 177 248 (Polychromatic418967fa.accept_11_5_1_6_1_774 60 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 177 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 59 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 177 248 (accept_3_2 58 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 177 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 57 177 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 177 248
  (Polychromatic418967fa.accept_9_2_6_5_1_227 56 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 177 248 (accept_3_2 55 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 177 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 54 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 177 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 53 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 177 248 (accept_3_2 52 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 177 248 (Polychromatic418967fa.accept_11_7_1_6_1_1281 51 177 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 177 248
  (Polychromatic418967fa.accept_7_1_2_3_1_257 50 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 177 248 (accept_3_2 49 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 177 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 48 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 177 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 47 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 177 248 (accept_3_2 46 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 177 248 (Polychromatic418967fa.accept_10_5_7_8_1_1176 45 177 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 177 248
  (Polychromatic418967fa.accept_9_8_6_5_1_513 44 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 177 248 (accept_3_2 43 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 177 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 42 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 177 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 41 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 177 248 (accept_3_2 40 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 177 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 39 177 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 177 248
  (Polychromatic418967fa.accept_9_2_6_5_1_227 38 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 177 248 (accept_3_2 37 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 177 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 36 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 177 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 35 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 177 248 (accept_3_2 34 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 177 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 33 177 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 177 248
  (Polychromatic418967fa.accept_13_6_8_1_1_2913 32 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 177 248 (accept_3_2 31 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 177 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 30 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 177 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 29 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 177 248 (accept_3_2 28 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 177 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 27 177 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 177 248
  (Polychromatic418967fa.accept_7_5_2_3_1_106 26 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 177 248 (accept_3_2 25 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 177 248 (Polychromatic418967fa.accept_13_11_8_1_1_3815 24 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 177 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 23 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 177 248 (accept_3_2 22 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 177 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 21 177 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 177 248
  (Polychromatic418967fa.accept_7_6_2_3_1_107 20 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 177 248 (accept_3_2 19 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 177 248 (Polychromatic418967fa.accept_11_7_1_6_1_1281 18 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 177 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 17 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 177 248 (accept_3_2 16 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 177 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 15 177 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 177 248
  (Polychromatic418967fa.accept_17_14_7_10_1_7808 14 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 177 248 (accept_3_2 13 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 177 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 12 177 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 177 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 11 177 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 177 248 (accept_3_2 10 177 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 177 248 (Polychromatic418967fa.accept_10_9_7_8_1_1184
  9 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 177 248
  (Polychromatic418967fa.accept_7_1_2_3_1_257 8 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 177 248 (accept_3_2 7 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  177 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 6 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 177 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 5 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 177 248 (accept_3_2 4 177 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 177 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 3 177 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 177 248
  (Polychromatic418967fa.accept_9_2_6_5_1_227 2 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 177 248 (accept_3_2 1 177 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 177
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 73 176 248 (Eq.refl Bool.true)
  (allA_succ_of_gcd 72 176 248 8 9 22 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 176 248 (Polychromatic418967fa.accept_13_6_7_1_1_335 71 176 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 176 248 2 35 88 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 176 248
  (Polychromatic418967fa.accept_19_12_5_1_1_11093 69 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 68 176 248 4 17 44 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 67 176 248 (accept_3_2 67 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 176 248 2 33 88 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 176 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 65 176 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 176 248 8 8 22 31 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 176 248
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 63 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 176 248 2 31 88 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 176 248 (accept_3_2 61 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 176 248 4 15 44 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 176 248 (Polychromatic418967fa.accept_25_9_1_23_1_15027 59 176 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 176 248 2 29 88 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 176 248
  (Polychromatic418967fa.accept_15_12_11_8_1_1392 57 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 56 176 248 8 7 22 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 55 176 248 (accept_3_2 55 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 176 248 2 27 88 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 176 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 53 176 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 176 248 4 13 44 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 176 248
  (Polychromatic418967fa.accept_7_2_1_3_1_102 51 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 176 248 2 25 88 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 176 248 (accept_3_2 49 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 176 248 8 6 22 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 176 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 47 176 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 176 248 2 23 88 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 176 248 (Polychromatic418967fa.accept_13_6_7_1_1_335
  45 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 176 248 4 11 44 62
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 176 248
  (accept_3_2 43 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 176 248 2 21 88 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 176 248
  (Polychromatic418967fa.accept_19_3_5_1_1_6811 41 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 176 248 8 5 22 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 39 176 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 39 176 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 176 248 2 19 88 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 176 248 (accept_3_2 37 176 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 36 176 248 4 9 44 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 176 248 (Polychromatic418967fa.accept_15_5_11_8_1_1391 35 176
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 176 248 2 17 88 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 176 248
  (Polychromatic418967fa.accept_7_5_1_3_1_103 33 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 176 248 8 4 22 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 31 176 248 (accept_3_2 31 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30
  176 248 2 15 88 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 176 248 (Polychromatic418967fa.accept_13_3_7_1_1_334 29 176 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 176 248 4 7 44 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 176 248
  (Polychromatic418967fa.accept_15_12_11_8_1_1392 27 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 26 176 248 2 13 88 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 25 176 248 (accept_3_2 25 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 176 248 8 3 22 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 176 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 23 176 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 176 248 2 11 88 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 176 248 (Polychromatic418967fa.accept_13_8_7_1_1_1385
  21 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 176 248 4 5 44 62
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 176 248
  (accept_3_2 19 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 176 248 2 9 88 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 176 248
  (Polychromatic418967fa.accept_25_17_1_23_1_11579 17 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 16 176 248 8 2 22 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 15 176 248 (Polychromatic418967fa.accept_19_15_5_1_1_5360 15 176 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 176 248 2 7 88 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 176 248 (accept_3_2 13 176 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 176 248 4 3 44 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 176 248
  (Polychromatic418967fa.accept_7_4_1_3_1_277 11 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 176 248 2 5 88 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 176 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 9 176 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 176 248 8 1 22 31 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 176 248 (accept_3_2 7 176 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 6 176 248 2 3 88 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 176 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 5 176 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 176 248 4 1 44 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 176 248
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 3 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 176 248 2 1 88 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 176 248 (accept_3_2 1 176 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 176
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 74 175 248 (Eq.refl
  Bool.true) (allA_of_3_0 74 175 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 75 174 248 (Eq.refl Bool.true)
  (allA_succ_of_gcd 74 174 248 2 37 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 174 248 (accept_3_2 73 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 174 248 2 36 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 174 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 71 174 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 174 248 2 35 87 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 174 248
  (Polychromatic418967fa.accept_9_6_3_5_1_240 69 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 174 248 2 34 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 174 248 (accept_3_2 67 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 174 248 2 33 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 174 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 65 174 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 174 248 2 32 87 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 174 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 63 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 174 248 2 31 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 174 248 (accept_3_2 61 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 174 248 2 30 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 174 248 (Polychromatic418967fa.accept_10_9_4_8_1_741 59 174 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 174 248 2 29 87 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 174 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 57 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 174 248 2 28 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 174 248 (accept_3_2 55 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 174 248 2 27 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 174 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 53 174 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 174 248 2 26 87 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 174 248
  (Polychromatic418967fa.accept_7_2_6_3_1_100 51 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 174 248 2 25 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 174 248 (accept_3_2 49 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 174 248 2 24 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 174 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 47 174 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 174 248 2 23 87 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 174 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 45 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 174 248 2 22 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 174 248 (accept_3_2 43 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 174 248 2 21 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 174 248 (Polychromatic418967fa.accept_22_19_20_6_1_8814 41 174 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 174 248 2 20 87 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 174 248
  (Polychromatic418967fa.accept_7_4_6_3_1_271 39 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 174 248 2 19 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 174 248 (accept_3_2 37 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 174 248 2 18 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 174 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 35 174 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 174 248 2 17 87 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 174 248
  (Polychromatic418967fa.accept_9_6_3_5_1_240 33 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 174 248 2 16 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 174 248 (accept_3_2 31 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 174 248 2 15 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 174 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 29 174 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 174 248 2 14 87 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 174 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 27 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 174 248 2 13 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 174 248 (accept_3_2 25 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 174 248 2 12 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 174 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 23 174 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 174 248 2 11 87 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 174 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 21 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 174 248 2 10 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 174 248 (accept_3_2 19 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 174 248 2 9 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 174 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 17 174 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 174 248 2 8 87 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 174 248
  (Polychromatic418967fa.accept_9_6_3_5_1_240 15 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 174 248 2 7 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 174 248 (accept_3_2 13 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 174 248 2 6 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 174 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 11 174 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 174 248 2 5 87 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 174 248
  (Polychromatic418967fa.accept_7_2_6_3_1_100 9 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 174 248 2 4 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 174 248 (accept_3_2 7 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 174
  248 2 3 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  174 248 (Polychromatic418967fa.accept_19_5_3_1_1_4055 5 174 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 174 248 2 2 87 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 174 248 (Polychromatic418967fa.accept_11_3_9_6_1_105 3 174 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 174 248 2 1 87 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 174 248 (accept_3_2 1 174 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 174
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 76 173 248 (Eq.refl
  Bool.true) (allA_succ_of_accept 75 173 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 75 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 173 248 (Polychromatic418967fa.accept_12_2_5_8_1_159
  74 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 173 248 (accept_3_2 73
  173 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 173 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 72 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 173 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 71 173 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 173 248 (accept_3_2 70 173 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 173 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 69 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 173 248 (Polychromatic418967fa.accept_13_3_4_1_1_363
  68 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 173 248 (accept_3_2 67
  173 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 173 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 66 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 173 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 65 173 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 173 248 (accept_3_2 64 173 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 173 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 173 248 (Polychromatic418967fa.accept_9_8_2_5_1_237
  62 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 173 248 (accept_3_2 61
  173 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 173 248
  (Polychromatic418967fa.accept_9_6_2_5_1_506 60 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 173 248 (Polychromatic418967fa.accept_16_11_13_8_1_1578 59 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 173 248 (accept_3_2 58 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 173 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 173 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 173 248
  (Polychromatic418967fa.accept_10_6_3_8_1_1660 56 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 173 248 (accept_3_2 55 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 173 248 (Polychromatic418967fa.accept_14_12_5_10_1_2130 54 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 173 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 53 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 173 248 (accept_3_2 52 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 173 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 51 173 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 173 248
  (Polychromatic418967fa.accept_7_1_5_3_1_268 50 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 173 248 (accept_3_2 49 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 173 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 48 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 173 248 (Polychromatic418967fa.accept_11_3_8_6_1_788 47 173 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 173 248 (accept_3_2 46 173 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 173 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 173 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 173 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 44 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 173 248 (accept_3_2 43 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 173 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 42 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 173 248 (Polychromatic418967fa.accept_10_1_3_8_1_136 41 173 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 173 248 (accept_3_2 40 173 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 173 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 173 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 173 248
  (Polychromatic418967fa.accept_12_2_5_8_1_159 38 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 173 248 (accept_3_2 37 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 173 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 36 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 173 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 35 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 173 248 (accept_3_2 34 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 173 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 173 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 173 248
  (Polychromatic418967fa.accept_19_13_2_1_1_4054 32 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 173 248 (accept_3_2 31 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 173 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 30 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 173 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 29 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 173 248 (accept_3_2 28 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 173 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 173 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 173 248
  (Polychromatic418967fa.accept_9_8_2_5_1_237 26 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 173 248 (accept_3_2 25 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 173 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 24 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 173 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 23 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 173 248 (accept_3_2 22 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 173 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 173 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 173 248
  (Polychromatic418967fa.accept_16_4_13_8_1_3424 20 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 173 248 (accept_3_2 19 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 173 248 (Polychromatic418967fa.accept_13_5_4_1_1_364 18 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 173 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 17 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 173 248 (accept_3_2 16 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 173 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 173 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 173 248
  (Polychromatic418967fa.accept_11_3_8_6_1_788 14 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 173 248 (accept_3_2 13 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 173 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 12 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 173 248 (Polychromatic418967fa.accept_10_1_3_8_1_136 11 173 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 173 248 (accept_3_2 10 173 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 173 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 173 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 173 248
  (Polychromatic418967fa.accept_7_1_5_3_1_268 8 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 173 248 (accept_3_2 7 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  173 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 6 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 173 248 (Polychromatic418967fa.accept_10_5_3_8_1_1165 5 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 173 248 (accept_3_2 4 173 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 173 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 173 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 173 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 2 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 173 248 (accept_3_2 1 173 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 173
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 77 172 248 (Eq.refl
  Bool.true) (allA_of_3_0 77 172 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 78 171 248 (Eq.refl Bool.true)
  (allA_succ_of_accept 77 171 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 77 171 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 171 248 (accept_3_2 76 171 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 171 248 (Polychromatic418967fa.accept_17_7_1_10_1_2836 75 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 171 248
  (Polychromatic418967fa.accept_13_9_2_1_1_813 74 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 171 248 (accept_3_2 73 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 171 248 (Polychromatic418967fa.accept_21_9_3_17_1_4365 72 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 171 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 71 171 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 171 248 (accept_3_2 70 171 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 171 248 (Polychromatic418967fa.accept_10_9_1_8_1_755 69 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 171 248
  (Polychromatic418967fa.accept_13_3_2_1_1_2907 68 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 171 248 (accept_3_2 67 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 171 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 66 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 171 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 65 171 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 171 248 (accept_3_2 64 171 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 171 248 (Polychromatic418967fa.accept_10_3_1_8_1_132 63 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 171 248
  (Polychromatic418967fa.accept_14_6_3_10_1_3905 62 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 171 248 (accept_3_2 61 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 171 248 (Polychromatic418967fa.accept_16_12_11_8_1_832 60 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 171 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 59 171 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 171 248 (accept_3_2 58 171 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 171 248 (Polychromatic418967fa.accept_18_3_9_14_1_2219 57 171 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 171 248
  (Polychromatic418967fa.accept_21_14_3_17_1_15004 56 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 171 248 (accept_3_2 55 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 171 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 54 171 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 171 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 53 171 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 171 248 (accept_3_2 52 171 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 171 248
  (Polychromatic418967fa.accept_13_12_2_1_1_2909 51 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 171 248 (Polychromatic418967fa.accept_21_8_3_17_1_7399 50 171 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 171 248 (accept_3_2 49 171 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 171 248 (Polychromatic418967fa.accept_13_9_2_1_1_813 48 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 171 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 47 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 171 248 (accept_3_2 46 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 171 248 (Polychromatic418967fa.accept_13_6_2_1_1_2137 45 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 171 248 (Polychromatic418967fa.accept_15_14_6_8_1_1410 44 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 171 248 (accept_3_2 43 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 171 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 42 171
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 171 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 41 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 171 248 (accept_3_2 40 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 171 248 (Polychromatic418967fa.accept_10_9_1_8_1_755 39 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 171 248 (Polychromatic418967fa.accept_13_12_2_1_1_2909 38 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 171 248 (accept_3_2 37 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 171 248 (Polychromatic418967fa.accept_16_4_11_8_1_1574 36 171
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 171 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 35 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 171 248 (accept_3_2 34 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 171 248 (Polychromatic418967fa.accept_10_3_1_8_1_132 33 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 171 248 (Polychromatic418967fa.accept_13_6_2_1_1_2137 32 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 171 248 (accept_3_2 31 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 171 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 30 171
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 171 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 29 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 171 248 (accept_3_2 28 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 171 248 (Polychromatic418967fa.accept_14_13_3_10_1_2159 27 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 171 248 (Polychromatic418967fa.accept_17_9_1_10_1_2859 26 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 171 248 (accept_3_2 25 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 171 248 (Polychromatic418967fa.accept_17_7_1_10_1_2836 24 171
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 171 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 23 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 171 248 (accept_3_2 22 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 171 248 (Polychromatic418967fa.accept_14_7_3_10_1_1364 21 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 171 248 (Polychromatic418967fa.accept_14_6_3_10_1_3905 20 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 171 248 (accept_3_2 19 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 171 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 18 171
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 171 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 17 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 171 248 (accept_3_2 16 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 171 248 (Polychromatic418967fa.accept_21_15_3_17_1_9108 15 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 171 248 (Polychromatic418967fa.accept_15_14_6_8_1_1410 14 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 171 248 (accept_3_2 13 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 171 248 (Polychromatic418967fa.accept_13_12_2_1_1_2909 12 171
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 171 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 11 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 171 248 (accept_3_2 10 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  171 248 (Polychromatic418967fa.accept_10_9_1_8_1_755 9 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 171 248 (Polychromatic418967fa.accept_21_8_3_17_1_7399 8 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 171 248 (accept_3_2 7 171 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 171 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 6 171 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 171 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 5 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 171 248 (accept_3_2 4 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  171 248 (Polychromatic418967fa.accept_10_3_1_8_1_132 3 171 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 171 248 (Polychromatic418967fa.accept_15_2_6_8_1_754 2 171 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 171 248 (accept_3_2 1 171 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 171 248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 79 170 248 (Eq.refl Bool.true) (allA_succ_of_gcd 78 170 248 2 39 85 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 170 248
  (Polychromatic418967fa.accept_12_5_2_8_1_172 77 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 170 248 2 38 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 170 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 75 170 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 170 248 2 37 85 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 170 248 (accept_3_2 73 170 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 170 248 2 36 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 170 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 71
  170 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 170 248 2 35 85 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 170 248
  (Polychromatic418967fa.accept_7_6_2_3_1_107 69 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 170 248 2 34 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 170 248 (accept_3_2 67 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 170 248 2 33 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 170 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 65 170 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 170 248 2 32 85 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 170 248
  (Polychromatic418967fa.accept_15_3_5_8_1_1387 63 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 170 248 2 31 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 170 248 (accept_3_2 61 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 170 248 2 30 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 170 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 59 170 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 170 248 2 29 85 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 170 248
  (Polychromatic418967fa.accept_7_1_2_3_1_257 57 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 170 248 2 28 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 170 248 (accept_3_2 55 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 170 248 2 27 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 170 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 53 170 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 170 248 2 26 85 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 170 248
  (Polychromatic418967fa.accept_9_6_8_5_1_837 51 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 170 248 2 25 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 170 248 (accept_3_2 49 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 170 248 2 24 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 170 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 47 170 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 170 248 2 23 85 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 170 248
  (Polychromatic418967fa.accept_11_1_5_6_1_397 45 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 170 248 2 22 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 170 248 (accept_3_2 43 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 170 248 2 21 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 170 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 41 170 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 170 248 2 20 85 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 170 248
  (Polychromatic418967fa.accept_9_3_8_5_1_65 39 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 170 248 2 19 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 170 248 (accept_3_2 37 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 170 248 2 18 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 170 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 35 170 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 170 248 2 17 85 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 170 248
  (Polychromatic418967fa.accept_7_5_2_3_1_106 33 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 170 248 2 16 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 170 248 (accept_3_2 31 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 170 248 2 15 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 170 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 29 170 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 170 248 2 14 85 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 170 248
  (Polychromatic418967fa.accept_7_6_2_3_1_107 27 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 170 248 2 13 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 170 248 (accept_3_2 25 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 170 248 2 12 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 170 248 (Polychromatic418967fa.accept_11_1_5_6_1_397 23 170 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 170 248 2 11 85 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 170 248
  (Polychromatic418967fa.accept_9_3_8_5_1_65 21 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 170 248 2 10 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 170 248 (accept_3_2 19 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 170 248 2 9 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 170 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 17 170 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 170 248 2 8 85 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 170 248
  (Polychromatic418967fa.accept_7_1_2_3_1_257 15 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 170 248 2 7 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 170 248 (accept_3_2 13 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 170 248 2 6 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 170 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 11 170 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 170 248 2 5 85 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 170 248
  (Polychromatic418967fa.accept_21_9_2_17_1_7394 9 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 170 248 2 4 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 170 248 (accept_3_2 7 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 170
  248 2 3 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  170 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 5 170 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 170 248 2 2 85 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 170 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 3 170 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 170 248 2 1 85 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 170 248 (accept_3_2 1 170 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 170
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 80 169 248 (Eq.refl
  Bool.true) (allA_of_3_0 80 169 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 81 168 248 (Eq.refl Bool.true)
  (allA_succ_of_gcd 80 168 248 8 10 21 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 168 248 (accept_3_2 79 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 168 248 2 39 84 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 168 248 (Polychromatic418967fa.accept_25_2_18_23_1_15026 77 168 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 168 248 4 19 42 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 168 248
  (Polychromatic418967fa.accept_9_3_6_5_1_63 75 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 168 248 2 37 84 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 168 248 (accept_3_2 73 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 168 248 8 9 21 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 168 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 71 168 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 168 248 2 35 84 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 168 248 (Polychromatic418967fa.accept_15_9_3_8_1_3155
  69 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 168 248 4 17 42 62
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 168 248
  (accept_3_2 67 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 168 248 2 33 84 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 168 248
  (Polychromatic418967fa.accept_9_2_6_5_1_227 65 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 168 248 8 8 21 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 63 168 248 (Polychromatic418967fa.accept_11_8_3_6_1_1855 63 168 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 168 248 2 31 84 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 168 248 (accept_3_2 61 168 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 60 168 248 4 15 42 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 168 248 (Polychromatic418967fa.accept_17_8_15_10_1_10367 59 168
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 168 248 2 29 84 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 168 248
  (Polychromatic418967fa.accept_9_3_6_5_1_63 57 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 168 248 8 7 21 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 55 168 248 (accept_3_2 55 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54
  168 248 2 27 84 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 168 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 53 168 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 168 248 4 13 42 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 168 248
  (Polychromatic418967fa.accept_19_13_16_1_1_4044 51 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 50 168 248 2 25 84 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 49 168 248 (accept_3_2 49 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 168 248 8 6 21 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 168 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 47 168 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 168 248 2 23 84 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 168 248 (Polychromatic418967fa.accept_18_9_6_14_1_5913
  45 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 168 248 4 11 42 62
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 168 248
  (accept_3_2 43 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 168 248 2 21 84 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 168 248
  (Polychromatic418967fa.accept_11_8_3_6_1_1855 41 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 168 248 8 5 21 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 39 168 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 39 168 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 168 248 2 19 84 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 168 248 (accept_3_2 37 168 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 36 168 248 4 9 42 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 168 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 35 168 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 168 248 2 17 84 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 168 248
  (Polychromatic418967fa.accept_30_3_18_8_1_15025 33 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 32 168 248 8 4 21 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 31 168 248 (accept_3_2 31 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 168 248 2 15 84 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 168 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 29 168 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 168 248 4 7 42 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 168 248
  (Polychromatic418967fa.accept_15_12_3_8_1_5245 27 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 168 248 2 13 84 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 168 248 (accept_3_2 25 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 168 248 8 3 21 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 168 248 (Polychromatic418967fa.accept_19_4_16_1_1_8332 23 168 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 168 248 2 11 84 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 168 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 21
  168 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 168 248 4 5 42 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 168 248 (accept_3_2 19
  168 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 168 248 2 9 84 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 168 248
  (Polychromatic418967fa.accept_9_8_6_5_1_513 17 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 168 248 8 2 21 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 15 168 248 (Polychromatic418967fa.accept_13_2_12_1_1_343 15 168 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 168 248 2 7 84 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 168 248 (accept_3_2 13 168 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 12 168 248 4 3 42 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 168 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 11 168 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 168 248 2 5 84 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 168 248
  (Polychromatic418967fa.accept_11_9_3_6_1_797 9 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 168 248 8 1 21 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 168 248 (accept_3_2 7 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 168
  248 2 3 84 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  168 248 (Polychromatic418967fa.accept_13_5_12_1_1_2123 5 168 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 168 248 4 1 42 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 3 168 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 3 168 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 168 248 2 1 84 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 168 248 (accept_3_2 1 168 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 168
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 82 167 248 (Eq.refl
  Bool.true) (allA_succ_of_accept 81 167 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 81 167 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 167 248
  (Polychromatic418967fa.accept_18_8_5_14_1_3353 80 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 167 248 (accept_3_2 79 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 167 248 (Polychromatic418967fa.accept_19_2_15_1_1_3977 78 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 167 248 (Polychromatic418967fa.accept_13_12_11_1_1_2920 77 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 167 248 (accept_3_2 76 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 167 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 75 167 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 167 248
  (Polychromatic418967fa.accept_7_4_6_3_1_271 74 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 167 248 (accept_3_2 73 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 167 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 72 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 167 248 (Polychromatic418967fa.accept_19_14_15_1_1_6806 71 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 167 248 (accept_3_2 70 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 167 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 69 167 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 167 248
  (Polychromatic418967fa.accept_13_3_11_1_1_2122 68 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 167 248 (accept_3_2 67 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 167 248 (Polychromatic418967fa.accept_15_6_2_8_1_2223 66 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 167 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 65 167 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 167 248 (accept_3_2 64 167 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 167 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 167 248
  (Polychromatic418967fa.accept_12_2_11_8_1_504 62 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 167 248 (accept_3_2 61 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 167 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 60 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 167 248 (Polychromatic418967fa.accept_10_9_7_8_1_1184 59 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 167 248 (accept_3_2 58 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 167 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 167 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 167 248
  (Polychromatic418967fa.accept_17_5_14_10_1_2831 56 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 167 248 (accept_3_2 55 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 167 248 (Polychromatic418967fa.accept_15_9_2_8_1_1379 54 167 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 167 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 53 167 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 167 248 (accept_3_2 52 167 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 167 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 51
  167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 167 248
  (Polychromatic418967fa.accept_12_2_11_8_1_504 50 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 167 248 (accept_3_2 49 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 167 248 (Polychromatic418967fa.accept_11_4_2_6_1_389 48 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 167 248 (Polychromatic418967fa.accept_13_8_11_1_1_3789 47 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 167 248 (accept_3_2 46 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 167 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 167 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 167 248
  (Polychromatic418967fa.accept_7_2_6_3_1_100 44 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 167 248 (accept_3_2 43 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 167 248 (Polychromatic418967fa.accept_13_3_11_1_1_2122 42 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 167 248 (Polychromatic418967fa.accept_16_9_7_8_1_1588 41 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 167 248 (accept_3_2 40 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 167 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 167 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 167 248
  (Polychromatic418967fa.accept_12_2_11_8_1_504 38 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 167 248 (accept_3_2 37 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 167 248 (Polychromatic418967fa.accept_13_10_11_1_1_2152 36 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 167 248 (Polychromatic418967fa.accept_10_5_7_8_1_1176 35 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 167 248 (accept_3_2 34 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 167 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 167 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 167 248
  (Polychromatic418967fa.accept_7_4_6_3_1_271 32 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 167 248 (accept_3_2 31 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 167 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 30 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 167 248 (Polychromatic418967fa.accept_10_9_7_8_1_1184 29 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 167 248 (accept_3_2 28 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 167 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 167 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 167 248
  (Polychromatic418967fa.accept_11_4_2_6_1_389 26 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 167 248 (accept_3_2 25 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 167 248 (Polychromatic418967fa.accept_15_9_2_8_1_1379 24 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 167 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 23 167 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 167 248 (accept_3_2 22 167 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 167 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 167 248
  (Polychromatic418967fa.accept_13_7_11_1_1_2903 20 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 167 248 (accept_3_2 19 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 167 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 18 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 167 248 (Polychromatic418967fa.accept_14_3_13_10_1_761 17 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 167 248 (accept_3_2 16 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 167 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 167 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 167 248
  (Polychromatic418967fa.accept_12_2_11_8_1_504 14 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 167 248 (accept_3_2 13 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 167 248 (Polychromatic418967fa.accept_13_12_11_1_1_2920 12 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 167 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 11 167 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 167 248 (accept_3_2 10 167 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 167 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 167 248
  (Polychromatic418967fa.accept_13_8_11_1_1_3789 8 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 167 248 (accept_3_2 7 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  167 248 (Polychromatic418967fa.accept_15_6_2_8_1_2223 6 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 167 248 (Polychromatic418967fa.accept_10_5_7_8_1_1176 5 167 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 167 248 (accept_3_2 4 167 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 167 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 167 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 167 248
  (Polychromatic418967fa.accept_7_2_6_3_1_100 2 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 167 248 (accept_3_2 1 167 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 167
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 83 166 248 (Eq.refl
  Bool.true) (allA_of_3_0 83 166 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 84 165 248 (Eq.refl Bool.true)
  (allA_succ_of_accept 83 165 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 83 165 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 165 248 (accept_3_2 82 165 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 165 248 (Polychromatic418967fa.accept_18_9_3_14_1_3361 81 165 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 165 248
  (Polychromatic418967fa.accept_9_8_3_5_1_241 80 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 165 248 (accept_3_2 79 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 165 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 78 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 165 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 77 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 165 248 (accept_3_2 76 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 165 248 (Polychromatic418967fa.accept_13_10_9_1_1_5609 75 165 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 165 248
  (Polychromatic418967fa.accept_9_2_3_5_1_60 74 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 165 248 (accept_3_2 73 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 165 248 (Polychromatic418967fa.accept_10_2_5_8_1_139 72 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 165 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 71 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 165 248 (accept_3_2 70 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 165 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 69 165 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 165 248
  (Polychromatic418967fa.accept_16_4_5_8_1_2425 68 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 165 248 (accept_3_2 67 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 165 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 66 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 165 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 65 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 165 248 (accept_3_2 64 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 165 248 (Polychromatic418967fa.accept_10_3_5_8_1_1132 63 165 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 165 248
  (Polychromatic418967fa.accept_7_6_4_3_1_266 62 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 165 248 (accept_3_2 61 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 165 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 60 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 165 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 59 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 165 248 (accept_3_2 58 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 165 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 57 165 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 165 248
  (Polychromatic418967fa.accept_9_2_3_5_1_60 56 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 165 248 (accept_3_2 55 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 165 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 54 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 165 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 53 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 165 248 (accept_3_2 52 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 165 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 51 165 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 165 248
  (Polychromatic418967fa.accept_7_1_4_3_1_21 50 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 165 248 (accept_3_2 49 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 165 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 48 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 165 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 47 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 165 248 (accept_3_2 46 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 165 248 (Polychromatic418967fa.accept_13_6_9_1_1_5604 45 165 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 165 248
  (Polychromatic418967fa.accept_9_8_3_5_1_241 44 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 165 248 (accept_3_2 43 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 165 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 42 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 165 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 41 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 165 248 (accept_3_2 40 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 165 248 (Polychromatic418967fa.accept_17_5_12_10_1_3963 39 165 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 165 248
  (Polychromatic418967fa.accept_9_2_3_5_1_60 38 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 165 248 (accept_3_2 37 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 165 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 36 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 165 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 35 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 165 248 (accept_3_2 34 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 165 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 33 165 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 165 248
  (Polychromatic418967fa.accept_10_2_5_8_1_139 32 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 165 248 (accept_3_2 31 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 165 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 30 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 165 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 29 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 165 248 (accept_3_2 28 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 165 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 27 165 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 165 248
  (Polychromatic418967fa.accept_9_8_3_5_1_241 26 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 165 248 (accept_3_2 25 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 165 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 24 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 165 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 23 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 165 248 (accept_3_2 22 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 165 248 (Polychromatic418967fa.accept_13_8_9_1_1_2147 21 165 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 165 248
  (Polychromatic418967fa.accept_7_6_4_3_1_266 20 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 165 248 (accept_3_2 19 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 165 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 18 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 165 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 17 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 165 248 (accept_3_2 16 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 165 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 15 165 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 165 248
  (Polychromatic418967fa.accept_19_14_13_1_1_11075 14 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 165 248 (accept_3_2 13 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 165 248 (Polychromatic418967fa.accept_10_2_5_8_1_139 12 165 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 165 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 11 165 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 165 248 (accept_3_2 10 165 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 165 248 (Polychromatic418967fa.accept_18_9_3_14_1_3361
  9 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 165 248
  (Polychromatic418967fa.accept_7_1_4_3_1_21 8 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 165 248 (accept_3_2 7 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  165 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 6 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 165 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 5 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 165 248 (accept_3_2 4 165 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 165 248 (Polychromatic418967fa.accept_10_3_5_8_1_1132 3 165 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 165 248
  (Polychromatic418967fa.accept_9_2_3_5_1_60 2 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 165 248 (accept_3_2 1 165 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 165
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 85 164 248
  (Eq.refl Bool.true) (allA_succ_of_gcd 84 164 248 4 21 41 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 164 248 (Polychromatic418967fa.accept_13_5_8_1_1_2161 83 164
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 164 248 2 41 82 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 164 248
  (Polychromatic418967fa.accept_15_6_14_8_1_245 81 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 164 248 4 20 41 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 164 248 (accept_3_2 79 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 164 248 2 39 82 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 164 248 (Polychromatic418967fa.accept_13_12_8_1_1_825 77 164 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 164 248 4 19 41 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 164 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 75 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 164 248 2 37 82 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 164 248 (accept_3_2 73 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 164 248 4 18 41 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 164 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 71 164 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 164 248 2 35 82 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 164 248
  (Polychromatic418967fa.accept_9_6_2_5_1_506 69 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 164 248 4 17 41 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 164 248 (accept_3_2 67 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 164 248 2 33 82 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 164 248 (Polychromatic418967fa.accept_15_5_14_8_1_1376 65 164 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 164 248 4 16 41 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 164 248
  (Polychromatic418967fa.accept_13_11_8_1_1_3815 63 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 164 248 2 31 82 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 164 248 (accept_3_2 61 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 164 248 4 15 41 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 164 248 (Polychromatic418967fa.accept_10_9_4_8_1_741 59 164 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 164 248 2 29 82 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 164 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 57 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 164 248 4 14 41 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 164 248 (accept_3_2 55 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 164 248 2 27 82 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 164 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 53 164 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 164 248 4 13 41 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 164 248
  (Polychromatic418967fa.accept_9_6_2_5_1_506 51 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 164 248 2 25 82 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 164 248 (accept_3_2 49 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 164 248 4 12 41 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 164 248 (Polychromatic418967fa.accept_16_15_4_8_1_1562 47 164 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 164 248 2 23 82 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 164 248
  (Polychromatic418967fa.accept_13_6_8_1_1_2913 45 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 164 248 4 11 41 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 164 248 (accept_3_2 43 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 164 248 2 21 82 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 164 248 (Polychromatic418967fa.accept_16_9_4_8_1_2533 41 164 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 164 248 4 10 41 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 164 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 39 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 164 248 2 19 82 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 164 248 (accept_3_2 37 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 164 248 4 9 41 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 164 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 35 164 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 164 248 2 17 82 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 164 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 33
  164 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 164 248 4 8 41 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 164 248 (accept_3_2 31
  164 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 164 248 2 15 82 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 164 248
  (Polychromatic418967fa.accept_10_9_4_8_1_741 29 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 164 248 4 7 41 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 164 248 (Polychromatic418967fa.accept_11_5_10_6_1_793 27 164 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 164 248 2 13 82 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 164 248 (accept_3_2 25 164 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 24 164 248 4 6 41 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 164 248 (Polychromatic418967fa.accept_16_7_4_8_1_2487 23 164
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 164 248 2 11 82 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 164 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 21 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 164 248 4 5 41 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 164 248 (accept_3_2 19 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18
  164 248 2 9 82 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 164 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 17 164 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 164 248 4 4 41 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 164 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 15
  164 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 164 248 2 7 82 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 164 248 (accept_3_2 13
  164 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 164 248 4 3 41 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 164 248
  (Polychromatic418967fa.accept_13_11_8_1_1_3815 11 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 164 248 2 5 82 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 164 248 (Polychromatic418967fa.accept_10_9_4_8_1_741 9 164 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 164 248 4 2 41 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 164 248 (accept_3_2 7 164 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 6 164 248 2 3 82 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 164 248 (Polychromatic418967fa.accept_11_5_10_6_1_793 5 164 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 164 248 4 1 41 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 164 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 3 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 164 248 2 1 82 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 164 248 (accept_3_2 1 164 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 164
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 86 163 248
  (Eq.refl Bool.true) (allA_of_3_0 86 163 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 87 162 248 (Eq.refl
  Bool.true) (allA_succ_of_gcd 86 162 248 2 43 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 85 162 248 (accept_3_2 85 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 162 248 2 42 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 162 248 (Polychromatic418967fa.accept_13_5_6_1_1_822 83 162 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 162 248 2 41 81 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 162 248
  (Polychromatic418967fa.accept_7_4_1_3_1_277 81 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 162 248 2 40 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 162 248 (accept_3_2 79 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 162 248 2 39 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 162 248 (Polychromatic418967fa.accept_21_14_15_17_1_2972 77 162 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 162 248 2 38 81 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 162 248
  (Polychromatic418967fa.accept_7_5_1_3_1_103 75 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 162 248 2 37 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 162 248 (accept_3_2 73 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 162 248 2 36 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 162 248 (Polychromatic418967fa.accept_15_11_12_8_1_739 71 162 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 162 248 2 35 81 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 162 248
  (Polychromatic418967fa.accept_11_3_8_6_1_788 69 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 162 248 2 34 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 162 248 (accept_3_2 67 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 162 248 2 33 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 162 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 65 162 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 162 248 2 32 81 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 162 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 63 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 162 248 2 31 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 162 248 (accept_3_2 61 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 162 248 2 30 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 162 248 (Polychromatic418967fa.accept_13_7_6_1_1_368 59 162 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 162 248 2 29 81 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 162 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 57 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 162 248 2 28 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 162 248 (accept_3_2 55 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 162 248 2 27 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 162 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 53 162 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 162 248 2 26 81 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 162 248
  (Polychromatic418967fa.accept_7_2_1_3_1_102 51 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 162 248 2 25 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 162 248 (accept_3_2 49 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 162 248 2 24 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 162 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 47 162 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 162 248 2 23 81 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 162 248
  (Polychromatic418967fa.accept_10_5_2_8_1_135 45 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 162 248 2 22 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 162 248 (accept_3_2 43 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 162 248 2 21 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 162 248 (Polychromatic418967fa.accept_13_2_6_1_1_3807 41 162 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 162 248 2 20 81 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 162 248
  (Polychromatic418967fa.accept_7_4_1_3_1_277 39 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 162 248 2 19 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 162 248 (accept_3_2 37 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 162 248 2 18 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 162 248 (Polychromatic418967fa.accept_10_5_2_8_1_135 35 162 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 162 248 2 17 81 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 162 248
  (Polychromatic418967fa.accept_7_5_1_3_1_103 33 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 162 248 2 16 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 162 248 (accept_3_2 31 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 162 248 2 15 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 162 248 (Polychromatic418967fa.accept_13_3_6_1_1_3797 29 162 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 162 248 2 14 81 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 162 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 27 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 162 248 2 13 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 162 248 (accept_3_2 25 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 162 248 2 12 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 162 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 23 162 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 162 248 2 11 81 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 162 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 21 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 162 248 2 10 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 162 248 (accept_3_2 19 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 162 248 2 9 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 162 248 (Polychromatic418967fa.accept_19_17_10_1_1_6795 17 162 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 162 248 2 8 81 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 162 248
  (Polychromatic418967fa.accept_10_5_2_8_1_135 15 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 162 248 2 7 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 162 248 (accept_3_2 13 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 162 248 2 6 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 162 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 11 162 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 162 248 2 5 81 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 162 248
  (Polychromatic418967fa.accept_7_2_1_3_1_102 9 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 162 248 2 4 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 162 248 (accept_3_2 7 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 162
  248 2 3 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  162 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 5 162 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 162 248 2 2 81 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 162 248 (Polychromatic418967fa.accept_11_3_8_6_1_788 3 162 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 162 248 2 1 81 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 162 248 (accept_3_2 1 162 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 162
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 88 161 248
  (Eq.refl Bool.true) (allA_succ_of_accept 87 161 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 87 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 161 248
  (Polychromatic418967fa.accept_12_2_5_8_1_159 86 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 161 248 (accept_3_2 85 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 161 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 84 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 161 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 83 161 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 161 248 (accept_3_2 82 161 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 161 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 81 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 161 248
  (Polychromatic418967fa.accept_15_5_11_8_1_1391 80 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 161 248 (accept_3_2 79 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 161 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 78 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 161 248 (Polychromatic418967fa.accept_13_12_5_1_1_1383 77 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 161 248 (accept_3_2 76 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 161 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 75 161 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 161 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 74 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 161 248 (accept_3_2 73 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 161 248 (Polychromatic418967fa.accept_15_12_11_8_1_1392 72 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 161 248 (Polychromatic418967fa.accept_13_6_5_1_1_834 71 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 161 248 (accept_3_2 70 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 161 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 69 161 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 161 248
  (Polychromatic418967fa.accept_13_3_5_1_1_2144 68 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 161 248 (accept_3_2 67 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 161 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 66 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 161 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 65 161 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 161 248 (accept_3_2 64 161 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 161 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 161 248
  (Polychromatic418967fa.accept_12_2_5_8_1_159 62 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 161 248 (accept_3_2 61 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 161 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 60 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 161 248 (Polychromatic418967fa.accept_10_9_1_8_1_755 59 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 161 248 (accept_3_2 58 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 161 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 161 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 161 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 56 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 161 248 (accept_3_2 55 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 161 248 (Polychromatic418967fa.accept_24_6_17_8_1_15024 54 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 161 248 (Polychromatic418967fa.accept_10_3_1_8_1_132 53 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 161 248 (accept_3_2 52 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 161 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 51 161 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 161 248
  (Polychromatic418967fa.accept_12_2_5_8_1_159 50 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 161 248 (accept_3_2 49 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 161 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 48 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 161 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 47 161 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 161 248 (accept_3_2 46 161 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 161 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 161 248
  (Polychromatic418967fa.accept_16_12_1_8_1_5767 44 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 161 248 (accept_3_2 43 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 161 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 42 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 161 248 (Polychromatic418967fa.accept_16_9_1_8_1_5766 41 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 161 248 (accept_3_2 40 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 161 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 161 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 161 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 38 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 161 248 (accept_3_2 37 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 161 248 (Polychromatic418967fa.accept_16_4_1_8_1_835 36 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 161 248 (Polychromatic418967fa.accept_13_9_5_1_1_1382 35 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 161 248 (accept_3_2 34 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 161 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 161 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 161 248
  (Polychromatic418967fa.accept_13_6_5_1_1_834 32 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 161 248 (accept_3_2 31 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 161 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 30 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 161 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 29 161 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 161 248 (accept_3_2 28 161 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 161 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 161 248
  (Polychromatic418967fa.accept_12_2_5_8_1_159 26 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 161 248 (accept_3_2 25 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 161 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 24 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 161 248 (Polychromatic418967fa.accept_10_3_1_8_1_132 23 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 161 248 (accept_3_2 22 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 161 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 161 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 161 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 20 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 161 248 (accept_3_2 19 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 161 248 (Polychromatic418967fa.accept_14_4_7_10_1_3888 18 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 161 248 (Polychromatic418967fa.accept_13_4_5_1_1_833 17 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 161 248 (accept_3_2 16 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 161 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 161 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 161 248
  (Polychromatic418967fa.accept_12_2_5_8_1_159 14 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 161 248 (accept_3_2 13 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 161 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 12 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 161 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 11 161 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 161 248 (accept_3_2 10 161 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 161 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 161 248
  (Polychromatic418967fa.accept_13_8_5_1_1_1381 8 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 161 248 (accept_3_2 7 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  161 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 6 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 161 248 (Polychromatic418967fa.accept_15_5_11_8_1_1391 5 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 161 248 (accept_3_2 4 161 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 161 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 161 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 161 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 2 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 161 248 (accept_3_2 1 161 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 161
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 89 160 248
  (Eq.refl Bool.true) (allA_of_3_0 89 160 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 90 159 248 (Eq.refl
  Bool.true) (allA_succ_of_accept 89 159 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 89 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 159 248 (accept_3_2 88 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 159 248 (Polychromatic418967fa.accept_10_7_9_8_1_1135 87 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 159 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 86 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 159 248 (accept_3_2 85 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 159 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 84 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 159 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 83 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 159 248 (accept_3_2 82 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 159 248 (Polychromatic418967fa.accept_10_1_9_8_1_123 81 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 159 248
  (Polychromatic418967fa.accept_9_8_6_5_1_513 80 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 159 248 (accept_3_2 79 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 159 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 78 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 159 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 77 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 159 248 (accept_3_2 76 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 159 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 75 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 159 248
  (Polychromatic418967fa.accept_9_2_6_5_1_227 74 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 159 248 (accept_3_2 73 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 159 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 72 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 159 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 71 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 159 248 (accept_3_2 70 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 159 248 (Polychromatic418967fa.accept_13_4_3_1_1_2898 69 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 159 248
  (Polychromatic418967fa.accept_14_12_5_10_1_2130 68 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 159 248 (accept_3_2 67 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 159 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 66 159 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 159 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 65 159 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 159 248 (accept_3_2 64 159 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 159 248
  (Polychromatic418967fa.accept_13_11_3_1_1_1397 63 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 159 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 62 159 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 159 248 (accept_3_2 61 159 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 159 248 (Polychromatic418967fa.accept_16_12_15_8_1_4586 60 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 159 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 59 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 159 248 (accept_3_2 58 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 159 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 57 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 159 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 56 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 159 248 (accept_3_2 55 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 159 248 (Polychromatic418967fa.accept_10_4_9_8_1_125 54 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 159 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 53 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 159 248 (accept_3_2 52 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 159 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 51 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 159 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 50 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 159 248 (accept_3_2 49 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 159 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 48 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 159 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 47 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 159 248 (accept_3_2 46 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 159 248 (Polychromatic418967fa.accept_11_1_5_6_1_397 45 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 159 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 44 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 159 248 (accept_3_2 43 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 159 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 42 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 159 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 41 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 159 248 (accept_3_2 40 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 159 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 39 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 159 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 38 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 159 248 (accept_3_2 37 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 159 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 36 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 159 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 35 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 159 248 (accept_3_2 34 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 159 248 (Polychromatic418967fa.accept_13_7_3_1_1_814 33 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 159 248 (Polychromatic418967fa.accept_11_10_5_6_1_1842 32 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 159 248 (accept_3_2 31 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 159 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 30 159 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 159 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 29 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 159 248 (accept_3_2 28 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 159 248 (Polychromatic418967fa.accept_10_7_9_8_1_1135 27 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 159 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 26 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 159 248 (accept_3_2 25 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 159 248 (Polychromatic418967fa.accept_10_4_9_8_1_125 24 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 159 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 23 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 159 248 (accept_3_2 22 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 159 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 21 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 159 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 20 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 159 248 (accept_3_2 19 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 159 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 18 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 159 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 17 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 159 248 (accept_3_2 16 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 159 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 15 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 159 248 (Polychromatic418967fa.accept_10_4_9_8_1_125 14 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 159 248 (accept_3_2 13 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 159 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 12 159 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 159 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 11 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 159 248 (accept_3_2 10 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  159 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 9 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 159 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 8 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 159 248 (accept_3_2 7 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 159 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 6 159 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 159 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 5 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 159 248 (accept_3_2 4 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  159 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 3 159 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 159 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 2 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 159 248 (accept_3_2 1 159 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 159
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 91 158 248
  (Eq.refl Bool.true) (allA_succ_of_gcd 90 158 248 2 45 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 158 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 89 158 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 158 248 2 44 79 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 158 248
  (Polychromatic418967fa.accept_13_9_2_1_1_813 87 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 158 248 2 43 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 158 248 (accept_3_2 85 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 158 248 2 42 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 158 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 83 158 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 158 248 2 41 79 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 158 248
  (Polychromatic418967fa.accept_13_3_2_1_1_2907 81 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 158 248 2 40 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 158 248 (accept_3_2 79 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 158 248 2 39 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 158 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 77 158 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 158 248 2 38 79 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 158 248
  (Polychromatic418967fa.accept_19_18_6_1_1_12398 75 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 74 158 248 2 37 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 73 158 248 (accept_3_2 73 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 158 248 2 36 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 158 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 71 158 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 158 248 2 35 79 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 158 248
  (Polychromatic418967fa.accept_7_6_4_3_1_266 69 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 158 248 2 34 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 158 248 (accept_3_2 67 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 158 248 2 33 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 158 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 65 158 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 158 248 2 32 79 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 158 248
  (Polychromatic418967fa.accept_14_7_4_10_1_1351 63 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 158 248 2 31 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 158 248 (accept_3_2 61 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 158 248 2 30 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 158 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 59 158 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 158 248 2 29 79 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 158 248
  (Polychromatic418967fa.accept_7_1_4_3_1_21 57 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 158 248 2 28 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 158 248 (accept_3_2 55 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 158 248 2 27 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 158 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 53 158 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 158 248 2 26 79 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 158 248
  (Polychromatic418967fa.accept_13_12_2_1_1_2909 51 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 158 248 2 25 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 158 248 (accept_3_2 49 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 158 248 2 24 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 158 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 47 158 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 158 248 2 23 79 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 158 248
  (Polychromatic418967fa.accept_13_6_2_1_1_2137 45 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 158 248 2 22 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 158 248 (accept_3_2 43 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 158 248 2 21 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 158 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 41 158 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 158 248 2 20 79 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 158 248
  (Polychromatic418967fa.accept_22_17_4_6_1_15023 39 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 38 158 248 2 19 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 37 158 248 (accept_3_2 37 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 158 248 2 18 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 158 248 (Polychromatic418967fa.accept_11_2_4_6_1_2412 35 158 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 158 248 2 17 79 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 158 248
  (Polychromatic418967fa.accept_19_14_6_1_1_4022 33 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 158 248 2 16 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 158 248 (accept_3_2 31 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 158 248 2 15 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 158 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 29 158 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 158 248 2 14 79 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 158 248
  (Polychromatic418967fa.accept_7_6_4_3_1_266 27 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 158 248 2 13 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 158 248 (accept_3_2 25 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 158 248 2 12 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 158 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 23 158 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 158 248 2 11 79 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 158 248
  (Polychromatic418967fa.accept_14_7_4_10_1_1351 21 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 158 248 2 10 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 158 248 (accept_3_2 19 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 158 248 2 9 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 158 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 17 158 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 158 248 2 8 79 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 158 248
  (Polychromatic418967fa.accept_7_1_4_3_1_21 15 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 158 248 2 7 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 158 248 (accept_3_2 13 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 158 248 2 6 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 158 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 11 158 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 158 248 2 5 79 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 158 248
  (Polychromatic418967fa.accept_13_9_2_1_1_813 9 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 158 248 2 4 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 158 248 (accept_3_2 7 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 158
  248 2 3 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  158 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 5 158 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 158 248 2 2 79 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 158 248 (Polychromatic418967fa.accept_13_3_2_1_1_2907 3 158 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 158 248 2 1 79 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 158 248 (accept_3_2 1 158 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 158
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 92 157 248
  (Eq.refl Bool.true) (allA_of_3_0 92 157 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 93 156 248 (Eq.refl
  Bool.true) (allA_succ_of_gcd 92 156 248 4 23 39 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 91 156 248 (accept_3_2 91 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 156 248 2 45 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 156 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 89 156 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 156 248 4 22 39 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 156 248
  (Polychromatic418967fa.accept_9_6_3_5_1_240 87 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 156 248 2 43 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 156 248 (accept_3_2 85 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 156 248 4 21 39 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 156 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 83 156 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 156 248 2 41 78 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 156 248
  (Polychromatic418967fa.accept_11_4_2_6_1_389 81 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 156 248 4 20 39 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 156 248 (accept_3_2 79 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 156 248 2 39 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 156 248 (Polychromatic418967fa.accept_15_2_6_8_1_754 77 156 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 156 248 4 19 39 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 156 248
  (Polychromatic418967fa.accept_7_5_2_3_1_106 75 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 156 248 2 37 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 156 248 (accept_3_2 73 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 156 248 4 18 39 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 156 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 71 156 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 156 248 2 35 78 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 156 248
  (Polychromatic418967fa.accept_7_6_2_3_1_107 69 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 156 248 4 17 39 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 156 248 (accept_3_2 67 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 156 248 2 33 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 156 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 65 156 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 156 248 4 16 39 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 156 248
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 63 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 156 248 2 31 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 156 248 (accept_3_2 61 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 156 248 4 15 39 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 156 248 (Polychromatic418967fa.accept_11_4_2_6_1_389 59 156 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 156 248 2 29 78 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 156 248
  (Polychromatic418967fa.accept_7_1_2_3_1_257 57 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 156 248 4 14 39 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 156 248 (accept_3_2 55 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 156 248 2 27 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 156 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 53 156 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 156 248 4 13 39 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 156 248
  (Polychromatic418967fa.accept_9_6_3_5_1_240 51 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 156 248 2 25 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 156 248 (accept_3_2 49 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 156 248 4 12 39 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 156 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 47 156 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 156 248 2 23 78 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 156 248
  (Polychromatic418967fa.accept_16_13_12_8_1_2451 45 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 44 156 248 4 11 39 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 43 156 248 (accept_3_2 43 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 156 248 2 21 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 156 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 41 156 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 156 248 4 10 39 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 156 248
  (Polychromatic418967fa.accept_16_7_12_8_1_2450 39 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 156 248 2 19 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 156 248 (accept_3_2 37 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 156 248 4 9 39 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 156 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 35 156 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 156 248 2 17 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 156 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 33
  156 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 156 248 4 8 39 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 156 248 (accept_3_2 31
  156 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 156 248 2 15 78 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 156 248
  (Polychromatic418967fa.accept_7_1_2_3_1_257 29 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 156 248 4 7 39 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 156 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 27 156 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 156 248 2 13 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 156 248 (accept_3_2 25 156 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 24 156 248 4 6 39 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 156 248 (Polychromatic418967fa.accept_10_3_6_8_1_1169 23 156
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 156 248 2 11 78 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 156 248
  (Polychromatic418967fa.accept_16_5_12_8_1_2521 21 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 156 248 4 5 39 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 156 248 (accept_3_2 19 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18
  156 248 2 9 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 156 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 17 156 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 156 248 4 4 39 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 156 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 15
  156 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 156 248 2 7 78 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 156 248 (accept_3_2 13
  156 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 156 248 4 3 39 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 156 248
  (Polychromatic418967fa.accept_9_2_3_5_1_60 11 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 156 248 2 5 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 156 248 (Polychromatic418967fa.accept_16_9_12_8_1_1554 9 156 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 156 248 4 2 39 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 156 248 (accept_3_2 7 156 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 6 156 248 2 3 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 156 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 5 156 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 156 248 4 1 39 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 156 248
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 3 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 156 248 2 1 78 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 156 248 (accept_3_2 1 156 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 156
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 94 155
  248 (Eq.refl Bool.true) (allA_succ_of_gcd 93 155 248 31 3 5 8 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 155 248 (Polychromatic418967fa.accept_10_2_5_8_1_139 92 155 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 155 248 (accept_3_2 91 155 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 155 248
  (Polychromatic418967fa.accept_20_10_15_8_1_4818 90 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 155 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 89 155 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 155 248 (accept_3_2 88 155 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 155 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 87 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 155 248
  (Polychromatic418967fa.accept_7_2_1_3_1_102 86 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 155 248 (accept_3_2 85 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 155 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 84 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 155 248 (Polychromatic418967fa.accept_10_3_5_8_1_1132 83 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 155 248 (accept_3_2 82 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 155 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 81 155 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 155 248
  (Polychromatic418967fa.accept_9_8_2_5_1_237 80 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 155 248 (accept_3_2 79 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 155 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 78 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 155 248 (Polychromatic418967fa.accept_10_7_5_8_1_1167 77 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 155 248 (accept_3_2 76 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 155 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 75 155 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 155 248
  (Polychromatic418967fa.accept_7_4_1_3_1_277 74 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 155 248 (accept_3_2 73 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 155 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 72 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 155 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 71 155 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 155 248 (accept_3_2 70 155 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 155 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 69 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 155 248
  (Polychromatic418967fa.accept_7_5_1_3_1_103 68 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 155 248 (accept_3_2 67 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 155 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 66 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 155 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 65 155 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 155 248 (accept_3_2 64 155 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 155 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 155 248 31 2 5 8 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 155 248 (accept_3_2 61 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 155 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 60 155 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 155 248
  (Polychromatic418967fa.accept_15_14_5_8_1_3175 59 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 155 248 (accept_3_2 58 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 155 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 155 248 (Polychromatic418967fa.accept_15_11_5_8_1_3157 56 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 155 248 (accept_3_2 55 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 155 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 54 155 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 155 248
  (Polychromatic418967fa.accept_7_4_1_3_1_277 53 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 155 248 (accept_3_2 52 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 155 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 51 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 155 248 (Polychromatic418967fa.accept_12_2_11_8_1_504 50 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 155 248 (accept_3_2 49 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 155 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 48 155 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 155 248
  (Polychromatic418967fa.accept_7_5_1_3_1_103 47 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 155 248 (accept_3_2 46 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 155 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 155 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 44 155 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 155 248 (accept_3_2 43 155 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 155 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 42 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 155 248
  (Polychromatic418967fa.accept_13_2_12_1_1_343 41 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 155 248 (accept_3_2 40 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 155 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 155 248 (Polychromatic418967fa.accept_11_5_1_6_1_774 38 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 155 248 (accept_3_2 37 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 155 248 (Polychromatic418967fa.accept_16_4_11_8_1_1574 36 155
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 155 248
  (Polychromatic418967fa.accept_9_8_2_5_1_237 35 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 155 248 (accept_3_2 34 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 155 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 155 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 32 155 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 31 155 248 31 1 5 8 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 30 155 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 30
  155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 155 248
  (Polychromatic418967fa.accept_11_7_1_6_1_1281 29 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 155 248 (accept_3_2 28 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 155 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 155 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 26 155 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 155 248 (accept_3_2 25 155 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 155 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 24 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 155 248
  (Polychromatic418967fa.accept_7_2_1_3_1_102 23 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 155 248 (accept_3_2 22 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 155 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 155 248 (Polychromatic418967fa.accept_16_4_11_8_1_1574 20 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 155 248 (accept_3_2 19 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 155 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 18 155 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 155 248
  (Polychromatic418967fa.accept_9_8_2_5_1_237 17 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 155 248 (accept_3_2 16 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 155 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 155 248 (Polychromatic418967fa.accept_12_2_11_8_1_504 14 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 155 248 (accept_3_2 13 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 155 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 12 155 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 155 248
  (Polychromatic418967fa.accept_7_4_1_3_1_277 11 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 155 248 (accept_3_2 10 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  155 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 155 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 8 155 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 155 248 (accept_3_2 7 155 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 155 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 6 155 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 155 248
  (Polychromatic418967fa.accept_7_5_1_3_1_103 5 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 155 248 (accept_3_2 4 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  155 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 155 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 155 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 2 155 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 155 248 (accept_3_2 1 155 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 155
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 95 154
  248 (Eq.refl Bool.true) (allA_of_3_0 95 154 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 96 153 248
  (Eq.refl Bool.true) (allA_succ_of_accept 95 153 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 95 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 153 248 (accept_3_2 94 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 153 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 93 153 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 153 248
  (Polychromatic418967fa.accept_16_12_9_8_1_2508 92 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 153 248 (accept_3_2 91 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 153 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 90 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 153 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 89 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 153 248 (accept_3_2 88 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 153 248 (Polychromatic418967fa.accept_13_9_10_1_1_1389 87 153 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 153 248
  (Polychromatic418967fa.accept_7_2_6_3_1_100 86 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 153 248 (accept_3_2 85 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 153 248 (Polychromatic418967fa.accept_15_9_3_8_1_3155 84 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 153 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 83 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 153 248 (accept_3_2 82 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 153 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 81 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 153 248
  (Polychromatic418967fa.accept_15_5_3_8_1_748 80 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 153 248 (accept_3_2 79 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 153 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 78 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 153 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 77 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 153 248 (accept_3_2 76 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 153 248 (Polychromatic418967fa.accept_10_5_3_8_1_1165 75 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 153 248
  (Polychromatic418967fa.accept_7_4_6_3_1_271 74 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 153 248 (accept_3_2 73 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 153 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 72 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 153 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 71 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 153 248 (accept_3_2 70 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 153 248 (Polychromatic418967fa.accept_13_4_10_1_1_1390 69 153 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 153 248
  (Polychromatic418967fa.accept_16_4_9_8_1_2509 68 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 153 248 (accept_3_2 67 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 153 248 (Polychromatic418967fa.accept_10_6_3_8_1_1660 66 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 153 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 65 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 153 248 (accept_3_2 64 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 153 248 (Polychromatic418967fa.accept_13_11_10_1_1_1409 63 153 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 153 248
  (Polychromatic418967fa.accept_24_14_9_8_1_11688 62 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 153 248 (accept_3_2 61 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 153 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 60 153 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 153 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 59 153 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 153 248 (accept_3_2 58 153 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 153 248
  (Polychromatic418967fa.accept_15_12_3_8_1_5245 57 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 153 248 (Polychromatic418967fa.accept_10_6_3_8_1_1660 56 153 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 153 248 (accept_3_2 55 153 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 153 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 54 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 153 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 53 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 153 248 (accept_3_2 52 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 153 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 51 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 153 248 (Polychromatic418967fa.accept_13_11_10_1_1_1409 50 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 153 248 (accept_3_2 49 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 153 248 (Polychromatic418967fa.accept_13_9_10_1_1_1389 48 153
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 153 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 47 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 153 248 (accept_3_2 46 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 153 248 (Polychromatic418967fa.accept_10_5_3_8_1_1165 45 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 153 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 44 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 153 248 (accept_3_2 43 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 153 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 42 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 153 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 41 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 153 248 (accept_3_2 40 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 153 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 39 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 153 248 (Polychromatic418967fa.accept_11_5_10_6_1_793 38 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 153 248 (accept_3_2 37 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 153 248 (Polychromatic418967fa.accept_10_6_3_8_1_1660 36 153
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 153 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 35 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 153 248 (accept_3_2 34 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 153 248 (Polychromatic418967fa.accept_16_1_9_8_1_2438 33 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 153 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 32 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 153 248 (accept_3_2 31 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 153 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 30 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 153 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 29 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 153 248 (accept_3_2 28 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 153 248 (Polychromatic418967fa.accept_11_5_10_6_1_793 27 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 153 248 (Polychromatic418967fa.accept_10_6_3_8_1_1660 26 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 153 248 (accept_3_2 25 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 153 248 (Polychromatic418967fa.accept_13_11_10_1_1_1409 24 153
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 153 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 23 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 153 248 (accept_3_2 22 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 153 248 (Polychromatic418967fa.accept_10_1_3_8_1_136 21 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 153 248 (Polychromatic418967fa.accept_15_5_3_8_1_748 20 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 153 248 (accept_3_2 19 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 153 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 18 153 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 153 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 17 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 153 248 (accept_3_2 16 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 153 248 (Polychromatic418967fa.accept_10_5_3_8_1_1165 15 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 153 248 (Polychromatic418967fa.accept_20_14_13_8_1_4847 14 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 153 248 (accept_3_2 13 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 153 248 (Polychromatic418967fa.accept_15_12_3_8_1_5245 12 153
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 153 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 11 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 153 248 (accept_3_2 10 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  153 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 9 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 153 248 (Polychromatic418967fa.accept_23_8_15_18_1_15022 8 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 153 248 (accept_3_2 7 153 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 153 248 (Polychromatic418967fa.accept_10_6_3_8_1_1660 6 153 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 153 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 5 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 153 248 (accept_3_2 4 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  153 248 (Polychromatic418967fa.accept_14_3_13_10_1_761 3 153 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 153 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 2 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 153 248 (accept_3_2 1 153 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 153
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 97 152
  248 (Eq.refl Bool.true) (allA_succ_of_gcd 96 152 248 8 12 19 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 152 248 (Polychromatic418967fa.accept_10_5_2_8_1_135 95 152 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 152 248 2 47 76 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 152 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 93 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 152 248 4 23 38 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 152 248 (accept_3_2 91 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 152 248 2 45 76 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 152 248 (Polychromatic418967fa.accept_13_11_9_1_1_1407 89 152 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 152 248 8 11 19 31 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 152 248
  (Polychromatic418967fa.accept_9_6_8_5_1_837 87 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 152 248 2 43 76 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 152 248 (accept_3_2 85 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 152 248 4 21 38 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 152 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 83 152 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 152 248 2 41 76 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 152 248
  (Polychromatic418967fa.accept_15_6_2_8_1_2223 81 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 152 248 8 10 19 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 152 248 (accept_3_2 79 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 152 248 2 39 76 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 152 248 (Polychromatic418967fa.accept_17_9_16_10_1_362 77 152 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 152 248 4 19 38 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 152 248
  (Polychromatic418967fa.accept_9_3_8_5_1_65 75 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 152 248 2 37 76 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 152 248 (accept_3_2 73 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 152 248 8 9 19 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 152 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 71 152 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 152 248 2 35 76 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 152 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 69
  152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 152 248 4 17 38 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 152 248 (accept_3_2 67
  152 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 152 248 2 33 76 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 152 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 65 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 152 248 8 8 19 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 63 152 248 (Polychromatic418967fa.accept_13_11_9_1_1_1407 63 152 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 152 248 2 31 76 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 152 248 (accept_3_2 61 152 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 60 152 248 4 15 38 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 152 248 (Polychromatic418967fa.accept_18_5_8_14_1_1282 59 152
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 152 248 2 29 76 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 152 248
  (Polychromatic418967fa.accept_7_1_5_3_1_268 57 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 152 248 8 7 19 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 55 152 248 (accept_3_2 55 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54
  152 248 2 27 76 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 152 248 (Polychromatic418967fa.accept_21_11_5_17_1_760 53 152 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 152 248 4 13 38 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 152 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 51
  152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 152 248 2 25 76 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 152 248 (accept_3_2 49
  152 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 152 248 8 6 19 31 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 152 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 47 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 152 248 2 23 76 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 152 248 (Polychromatic418967fa.accept_10_5_2_8_1_135 45 152 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 152 248 4 11 38 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 152 248 (accept_3_2 43 152 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 152 248 2 21 76 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 152 248 (Polychromatic418967fa.accept_13_2_9_1_1_67 41
  152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 152 248 8 5 19 31 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 152 248
  (Polychromatic418967fa.accept_9_3_8_5_1_65 39 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 152 248 2 19 76 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 152 248 (accept_3_2 37 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 152 248 4 9 38 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 152 248 (Polychromatic418967fa.accept_10_5_2_8_1_135 35 152 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 152 248 2 17 76 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 152 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 33
  152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 152 248 8 4 19 31 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 152 248 (accept_3_2 31
  152 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 152 248 2 15 76 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 152 248
  (Polychromatic418967fa.accept_7_1_5_3_1_268 29 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 152 248 4 7 38 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 152 248 (Polychromatic418967fa.accept_23_4_14_18_1_15021 27 152 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 152 248 2 13 76 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 152 248 (accept_3_2 25 152 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 152 248 8 3 19 31 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 152 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 23
  152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 152 248 2 11 76 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 152 248
  (Polychromatic418967fa.accept_9_3_8_5_1_65 21 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 152 248 4 5 38 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 152 248 (accept_3_2 19 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18
  152 248 2 9 76 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 152 248 (Polychromatic418967fa.accept_28_17_12_24_1_15020 17 152 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 152 248 8 2 19 31 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 152 248
  (Polychromatic418967fa.accept_7_1_5_3_1_268 15 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 152 248 2 7 76 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 152 248 (accept_3_2 13 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 152 248 4 3 38 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 152 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 11 152 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 152 248 2 5 76 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 152 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 9
  152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 152 248 8 1 19 31 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 152 248 (accept_3_2 7
  152 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 152 248 2 3 76 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 152 248
  (Polychromatic418967fa.accept_10_5_2_8_1_135 5 152 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 4 152 248 4 1 38 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 3 152 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 3 152 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 152 248 2 1 76 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 152 248 (accept_3_2 1 152 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 152
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 98
  151 248 (Eq.refl Bool.true) (allA_of_3_0 98 151 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 99 150 248
  (Eq.refl Bool.true) (allA_succ_of_gcd 98 150 248 2 49 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 150 248 (accept_3_2 97 150 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 96 150 248 2 48 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 95 150 248 (Polychromatic418967fa.accept_20_15_10_8_1_6398 95 150 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 150 248 2 47 75 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 150 248
  (Polychromatic418967fa.accept_9_3_6_5_1_63 93 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 150 248 2 46 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 150 248 (accept_3_2 91 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 150 248 2 45 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 150 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 89 150 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 150 248 2 44 75 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 150 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 87 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 150 248 2 43 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 150 248 (accept_3_2 85 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 150 248 2 42 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 150 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 83 150 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 150 248 2 41 75 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 150 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 81 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 150 248 2 40 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 150 248 (accept_3_2 79 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 150 248 2 39 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 150 248 (Polychromatic418967fa.accept_20_17_10_8_1_9374 77 150 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 150 248 2 38 75 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 150 248
  (Polychromatic418967fa.accept_9_3_6_5_1_63 75 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 150 248 2 37 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 150 248 (accept_3_2 73 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 150 248 2 36 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 150 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 71 150 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 150 248 2 35 75 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 150 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 69 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 150 248 2 34 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 150 248 (accept_3_2 67 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 150 248 2 33 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 150 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 65 150 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 150 248 2 32 75 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 150 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 63 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 150 248 2 31 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 150 248 (accept_3_2 61 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 150 248 2 30 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 150 248 (Polychromatic418967fa.accept_23_13_12_18_1_11794 59 150 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 150 248 2 29 75 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 150 248
  (Polychromatic418967fa.accept_9_3_6_5_1_63 57 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 150 248 2 28 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 150 248 (accept_3_2 55 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 150 248 2 27 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 150 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 53 150 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 150 248 2 26 75 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 150 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 51 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 150 248 2 25 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 150 248 (accept_3_2 49 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 150 248 2 24 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 150 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 47 150 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 150 248 2 23 75 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 150 248
  (Polychromatic418967fa.accept_11_1_7_6_1_378 45 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 150 248 2 22 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 150 248 (accept_3_2 43 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 150 248 2 21 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 150 248 (Polychromatic418967fa.accept_17_7_14_10_1_1846 41 150 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 150 248 2 20 75 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 150 248
  (Polychromatic418967fa.accept_9_3_6_5_1_63 39 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 150 248 2 19 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 150 248 (accept_3_2 37 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 150 248 2 18 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 150 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 35 150 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 150 248 2 17 75 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 150 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 33 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 150 248 2 16 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 150 248 (accept_3_2 31 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 150 248 2 15 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 150 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 29 150 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 150 248 2 14 75 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 150 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 27 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 150 248 2 13 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 150 248 (accept_3_2 25 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 150 248 2 12 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 150 248 (Polychromatic418967fa.accept_11_1_7_6_1_378 23 150 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 150 248 2 11 75 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 150 248
  (Polychromatic418967fa.accept_9_3_6_5_1_63 21 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 150 248 2 10 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 150 248 (accept_3_2 19 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 150 248 2 9 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 150 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 17 150 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 150 248 2 8 75 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 150 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 15 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 150 248 2 7 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 150 248 (accept_3_2 13 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 150 248 2 6 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 150 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 11 150 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 150 248 2 5 75 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 150 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 9 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 150 248 2 4 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 150 248 (accept_3_2 7 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 150
  248 2 3 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  150 248 (Polychromatic418967fa.accept_17_5_14_10_1_2831 5 150 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 150 248 2 2 75 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 150 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 3 150 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 150 248 2 1 75 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 150 248 (accept_3_2 1 150 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 150
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 100
  149 248 (Eq.refl Bool.true) (allA_succ_of_accept 99 149 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 99 149 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 149 248
  (Polychromatic418967fa.accept_12_2_5_8_1_159 98 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 149 248 (accept_3_2 97 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 149 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 96 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 149 248 (Polychromatic418967fa.accept_15_5_14_8_1_1376 95 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 149 248 (accept_3_2 94 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 149 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 93 149 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 149 248
  (Polychromatic418967fa.accept_7_1_2_3_1_257 92 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 149 248 (accept_3_2 91 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 149 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 90 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 149 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 89 149 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 149 248 (accept_3_2 88 149 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 149 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 87 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 149 248
  (Polychromatic418967fa.accept_12_2_5_8_1_159 86 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 149 248 (accept_3_2 85 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 149 248 (Polychromatic418967fa.accept_10_4_9_8_1_125 84 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 149 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 83 149 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 149 248 (accept_3_2 82 149 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 149 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 81 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 149 248
  (Polychromatic418967fa.accept_13_2_6_1_1_3807 80 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 149 248 (accept_3_2 79 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 149 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 78 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 149 248 (Polychromatic418967fa.accept_10_7_9_8_1_1135 77 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 149 248 (accept_3_2 76 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 149 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 75 149 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 149 248
  (Polychromatic418967fa.accept_10_4_9_8_1_125 74 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 149 248 (accept_3_2 73 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 149 248 (Polychromatic418967fa.accept_13_7_6_1_1_368 72 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 149 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 71 149 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 149 248 (accept_3_2 70 149 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 149 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 69 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 149 248
  (Polychromatic418967fa.accept_7_5_2_3_1_106 68 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 149 248 (accept_3_2 67 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 149 248 (Polychromatic418967fa.accept_15_6_14_8_1_245 66 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 149 248 (Polychromatic418967fa.accept_15_5_14_8_1_1376 65 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 149 248 (accept_3_2 64 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 149 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 149 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 149 248
  (Polychromatic418967fa.accept_7_6_2_3_1_107 62 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 149 248 (accept_3_2 61 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 149 248 (Polychromatic418967fa.accept_13_8_6_1_1_3808 60 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 149 248 (Polychromatic418967fa.accept_13_7_6_1_1_368 59 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 149 248 (accept_3_2 58 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 149 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 149 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 149 248
  (Polychromatic418967fa.accept_17_5_13_10_1_3949 56 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 149 248 (accept_3_2 55 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 149 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 54 149 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 149 248 (Polychromatic418967fa.accept_19_15_16_1_1_11087 53
  149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 149 248 (accept_3_2 52
  149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 149 248
  (Polychromatic418967fa.accept_6_3_5_2_1_12 51 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 149 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 50 149 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 149 248 (accept_3_2 49 149 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 149 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 48 149 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 149 248 (Polychromatic418967fa.accept_7_5_2_3_1_106
  47 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 149 248 (accept_3_2 46
  149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 149 248
  (Polychromatic418967fa.accept_6_3_5_2_1_12 45 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 149 248 (Polychromatic418967fa.accept_10_4_9_8_1_125 44 149 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 149 248 (accept_3_2 43 149 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 149 248 (Polychromatic418967fa.accept_13_3_6_1_1_3797 42 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 149 248
  (Polychromatic418967fa.accept_7_6_2_3_1_107 41 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 149 248 (accept_3_2 40 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 149 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 149 248 (Polychromatic418967fa.accept_12_2_5_8_1_159 38 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 149 248 (accept_3_2 37 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 149 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 36 149 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 149 248
  (Polychromatic418967fa.accept_13_9_6_1_1_2902 35 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 149 248 (accept_3_2 34 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 149 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 149 248 (Polychromatic418967fa.accept_19_13_16_1_1_4044 32 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 149 248 (accept_3_2 31 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 149 248 (Polychromatic418967fa.accept_21_9_2_17_1_7394 30 149
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 149 248
  (Polychromatic418967fa.accept_7_1_2_3_1_257 29 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 149 248 (accept_3_2 28 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 149 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 149 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 26 149 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 149 248 (accept_3_2 25 149 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 149 248 (Polychromatic418967fa.accept_10_4_9_8_1_125 24 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 149 248
  (Polychromatic418967fa.accept_19_4_16_1_1_8332 23 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 149 248 (accept_3_2 22 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 149 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 149 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 20 149 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 149 248 (accept_3_2 19 149 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 149 248 (Polychromatic418967fa.accept_13_5_6_1_1_822 18 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 149 248
  (Polychromatic418967fa.accept_10_7_9_8_1_1135 17 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 149 248 (accept_3_2 16 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 149 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 149 248 (Polychromatic418967fa.accept_10_4_9_8_1_125 14 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 149 248 (accept_3_2 13 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 149 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 12 149 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 149 248
  (Polychromatic418967fa.accept_10_1_9_8_1_123 11 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 149 248 (accept_3_2 10 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  149 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 149 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 8 149 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 149 248 (accept_3_2 7 149 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 149 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 6 149 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 149 248
  (Polychromatic418967fa.accept_7_5_2_3_1_106 5 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 149 248 (accept_3_2 4 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  149 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 149 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 149 248 (Polychromatic418967fa.accept_12_2_5_8_1_159 2 149 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 149 248 (accept_3_2 1 149 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 149
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  101 148 248 (Eq.refl Bool.true) (allA_of_3_0 101 148 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 102 147
  248 (Eq.refl Bool.true) (allA_succ_of_accept 101 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 101 147 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 147 248 (accept_3_2 100 147 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 147 248 (Polychromatic418967fa.accept_10_9_7_8_1_1184
  99 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 147 248
  (Polychromatic418967fa.accept_9_8_3_5_1_241 98 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 147 248 (accept_3_2 97 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 147 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 96 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 95 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 147 248 (accept_3_2 94 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 147 248 (Polychromatic418967fa.accept_15_3_12_8_1_738 93 147 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 147 248
  (Polychromatic418967fa.accept_9_2_3_5_1_60 92 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 147 248 (accept_3_2 91 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 147 248 (Polychromatic418967fa.accept_11_2_4_6_1_2412 90 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 89 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 147 248 (accept_3_2 88 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 147 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 87 147 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 147 248
  (Polychromatic418967fa.accept_15_11_12_8_1_739 86 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 147 248 (accept_3_2 85 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 147 248 (Polychromatic418967fa.accept_16_4_3_8_1_2486 84 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 83 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 147 248 (accept_3_2 82 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 147 248 (Polychromatic418967fa.accept_13_3_4_1_1_363 81 147 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 147 248
  (Polychromatic418967fa.accept_9_8_3_5_1_241 80 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 147 248 (accept_3_2 79 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 147 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 78 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 77 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 147 248 (accept_3_2 76 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 147 248 (Polychromatic418967fa.accept_10_5_7_8_1_1176 75 147 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 147 248
  (Polychromatic418967fa.accept_9_2_3_5_1_60 74 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 147 248 (accept_3_2 73 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 147 248 (Polychromatic418967fa.accept_17_4_11_10_1_5167 72 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 71 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 147 248 (accept_3_2 70 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 147 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 69 147 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 147 248
  (Polychromatic418967fa.accept_11_2_4_6_1_2412 68 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 147 248 (accept_3_2 67 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 147 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 66 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 65 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 147 248 (accept_3_2 64 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 147 248 (Polychromatic418967fa.accept_15_3_12_8_1_738 63 147 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 147 248
  (Polychromatic418967fa.accept_9_8_3_5_1_241 62 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 147 248 (accept_3_2 61 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 147 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 60 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 59 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 147 248 (accept_3_2 58 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 147 248 (Polychromatic418967fa.accept_11_2_4_6_1_2412 57 147 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 147 248
  (Polychromatic418967fa.accept_9_2_3_5_1_60 56 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 147 248 (accept_3_2 55 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 147 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 54 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 53 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 147 248 (accept_3_2 52 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 147 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 51 147 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 147 248
  (Polychromatic418967fa.accept_15_5_12_8_1_3168 50 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 147 248 (accept_3_2 49 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 147 248 (Polychromatic418967fa.accept_15_3_12_8_1_738 48 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 47 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 147 248 (accept_3_2 46 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 147 248 (Polychromatic418967fa.accept_10_5_7_8_1_1176 45 147 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 147 248
  (Polychromatic418967fa.accept_9_8_3_5_1_241 44 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 147 248 (accept_3_2 43 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 147 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 42 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 41 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 147 248 (accept_3_2 40 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 147 248 (Polychromatic418967fa.accept_10_9_7_8_1_1184 39 147 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 147 248
  (Polychromatic418967fa.accept_9_2_3_5_1_60 38 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 147 248 (accept_3_2 37 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 147 248 (Polychromatic418967fa.accept_13_10_4_1_1_2142 36 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 35 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 147 248 (accept_3_2 34 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 147 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 33 147 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 147 248
  (Polychromatic418967fa.accept_14_4_7_10_1_3888 32 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 147 248 (accept_3_2 31 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 147 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 30 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 29 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 147 248 (accept_3_2 28 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 147 248 (Polychromatic418967fa.accept_16_11_3_8_1_4597 27 147 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 147 248
  (Polychromatic418967fa.accept_9_8_3_5_1_241 26 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 147 248 (accept_3_2 25 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 147 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 24 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 23 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 147 248 (accept_3_2 22 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 147 248 (Polychromatic418967fa.accept_16_5_3_8_1_4555 21 147 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 147 248
  (Polychromatic418967fa.accept_9_2_3_5_1_60 20 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 147 248 (accept_3_2 19 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 147 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 18 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 17 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 147 248 (accept_3_2 16 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 147 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 15 147 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 147 248
  (Polychromatic418967fa.accept_22_14_15_6_1_10468 14 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 147 248 (accept_3_2 13 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 147 248 (Polychromatic418967fa.accept_16_12_3_8_1_5729 12 147 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 11 147 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 147 248 (accept_3_2 10 147 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 147 248 (Polychromatic418967fa.accept_10_9_7_8_1_1184
  9 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 147 248
  (Polychromatic418967fa.accept_9_8_3_5_1_241 8 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 147 248 (accept_3_2 7 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  147 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 6 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 147 248 (Polychromatic418967fa.accept_6_5_3_2_1_68 5 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 147 248 (accept_3_2 4 147 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 147 248 (Polychromatic418967fa.accept_13_3_4_1_1_363 3 147 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 147 248
  (Polychromatic418967fa.accept_9_2_3_5_1_60 2 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 147 248 (accept_3_2 1 147 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 147
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  103 146 248 (Eq.refl Bool.true) (allA_succ_of_gcd 102 146 248 2 51 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 146 248 (Polychromatic418967fa.accept_12_5_2_8_1_172
  101 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 146 248 2 50 73 124
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 146 248
  (Polychromatic418967fa.accept_24_3_2_8_1_4572 99 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 146 248 2 49 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 146 248 (accept_3_2 97 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 146 248 2 48 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 146 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 95 146 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 146 248 2 47 73 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 146 248
  (Polychromatic418967fa.accept_7_2_6_3_1_100 93 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 146 248 2 46 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 146 248 (accept_3_2 91 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 146 248 2 45 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 146 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 89 146 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 146 248 2 44 73 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 146 248
  (Polychromatic418967fa.accept_9_6_2_5_1_506 87 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 146 248 2 43 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 146 248 (accept_3_2 85 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 146 248 2 42 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 146 248 (Polychromatic418967fa.accept_10_3_6_8_1_1169 83 146 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 146 248 2 41 73 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 146 248
  (Polychromatic418967fa.accept_7_4_6_3_1_271 81 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 146 248 2 40 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 146 248 (accept_3_2 79 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 146 248 2 39 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 146 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 77 146 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 146 248 2 38 73 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 146 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 75 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 146 248 2 37 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 146 248 (accept_3_2 73 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 146 248 2 36 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 146 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 71 146 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 146 248 2 35 73 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 146 248
  (Polychromatic418967fa.accept_9_6_2_5_1_506 69 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 146 248 2 34 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 146 248 (accept_3_2 67 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 146 248 2 33 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 146 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 65 146 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 146 248 2 32 73 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 146 248
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 63 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 146 248 2 31 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 146 248 (accept_3_2 61 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 146 248 2 30 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 146 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 59 146 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 146 248 2 29 73 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 146 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 57 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 146 248 2 28 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 146 248 (accept_3_2 55 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 146 248 2 27 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 146 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 53 146 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 146 248 2 26 73 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 146 248
  (Polychromatic418967fa.accept_7_2_6_3_1_100 51 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 146 248 2 25 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 146 248 (accept_3_2 49 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 146 248 2 24 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 146 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 47 146 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 146 248 2 23 73 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 146 248
  (Polychromatic418967fa.accept_13_6_3_1_1_1413 45 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 146 248 2 22 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 146 248 (accept_3_2 43 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 146 248 2 21 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 146 248 (Polychromatic418967fa.accept_11_8_3_6_1_1855 41 146 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 146 248 2 20 73 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 146 248
  (Polychromatic418967fa.accept_7_4_6_3_1_271 39 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 146 248 2 19 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 146 248 (accept_3_2 37 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 146 248 2 18 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 146 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 35 146 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 146 248 2 17 73 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 146 248
  (Polychromatic418967fa.accept_9_6_2_5_1_506 33 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 146 248 2 16 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 146 248 (accept_3_2 31 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 146 248 2 15 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 146 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 29 146 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 146 248 2 14 73 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 146 248
  (Polychromatic418967fa.accept_15_12_11_8_1_1392 27 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 26 146 248 2 13 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 25 146 248 (accept_3_2 25 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 146 248 2 12 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 146 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 23 146 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 146 248 2 11 73 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 146 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 21 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 146 248 2 10 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 146 248 (accept_3_2 19 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 146 248 2 9 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 146 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 17 146 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 146 248 2 8 73 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 146 248
  (Polychromatic418967fa.accept_9_6_2_5_1_506 15 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 146 248 2 7 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 146 248 (accept_3_2 13 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 146 248 2 6 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 146 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 11 146 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 146 248 2 5 73 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 146 248
  (Polychromatic418967fa.accept_7_2_6_3_1_100 9 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 146 248 2 4 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 146 248 (accept_3_2 7 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 146
  248 2 3 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  146 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 5 146 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 146 248 2 2 73 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 146 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 3 146 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 146 248 2 1 73 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 146 248 (accept_3_2 1 146 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 146
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  104 145 248 (Eq.refl Bool.true) (allA_of_3_0 104 145 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 105 144
  248 (Eq.refl Bool.true) (allA_succ_of_gcd 104 144 248 8 13 18 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 144 248 (accept_3_2 103 144 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 144 248 2 51 72 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 144 248 (Polychromatic418967fa.accept_19_6_11_1_1_6815 101 144 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 144 248 4 25 36 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 144 248
  (Polychromatic418967fa.accept_7_1_4_3_1_21 99 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 144 248 2 49 72 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 144 248 (accept_3_2 97 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 144 248 8 12 18 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 144 248 (Polychromatic418967fa.accept_11_7_1_6_1_1281 95 144 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 144 248 2 47 72 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 144 248
  (Polychromatic418967fa.accept_11_5_1_6_1_774 93 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 144 248 4 23 36 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 144 248 (accept_3_2 91 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 144 248 2 45 72 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 144 248 (Polychromatic418967fa.accept_10_9_4_8_1_741 89 144 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 144 248 8 11 18 31 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 144 248
  (Polychromatic418967fa.accept_17_2_8_10_1_2870 87 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 144 248 2 43 72 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 144 248 (accept_3_2 85 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 144 248 4 21 36 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 144 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 83 144 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 144 248 2 41 72 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 144 248
  (Polychromatic418967fa.accept_22_15_12_6_1_8744 81 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 80 144 248 8 10 18 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 79 144 248 (accept_3_2 79 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 144 248 2 39 72 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 144 248 (Polychromatic418967fa.accept_14_7_4_10_1_1351 77 144 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 144 248 4 19 36 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 144 248
  (Polychromatic418967fa.accept_19_18_11_1_1_4035 75 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 74 144 248 2 37 72 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 73 144 248 (accept_3_2 73 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 144 248 8 9 18 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 144 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 71 144 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 144 248 2 35 72 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 144 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 69
  144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 144 248 4 17 36 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 144 248 (accept_3_2 67
  144 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 144 248 2 33 72 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 144 248
  (Polychromatic418967fa.accept_19_8_11_1_1_8320 65 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 144 248 8 8 18 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 63 144 248 (Polychromatic418967fa.accept_14_7_4_10_1_1351 63 144 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 144 248 2 31 72 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 144 248 (accept_3_2 61 144 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 60 144 248 4 15 36 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 144 248 (Polychromatic418967fa.accept_10_9_4_8_1_741 59 144 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 144 248 2 29 72 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 144 248
  (Polychromatic418967fa.accept_7_1_4_3_1_21 57 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 144 248 8 7 18 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 55 144 248 (accept_3_2 55 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54
  144 248 2 27 72 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 144 248 (Polychromatic418967fa.accept_17_2_8_10_1_2870 53 144 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 144 248 4 13 36 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 144 248 (Polychromatic418967fa.accept_11_7_1_6_1_1281
  51 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 144 248 2 25 72 124
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 144 248
  (accept_3_2 49 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 144 248 8 6 18 31 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 144 248
  (Polychromatic418967fa.accept_15_2_9_8_1_736 47 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 144 248 2 23 72 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 144 248 (Polychromatic418967fa.accept_21_3_18_17_1_12031 45 144 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 144 248 4 11 36 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 144 248 (accept_3_2 43 144 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 144 248 2 21 72 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 144 248
  (Polychromatic418967fa.accept_7_6_4_3_1_266 41 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 144 248 8 5 18 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 39 144 248 (Polychromatic418967fa.accept_10_9_4_8_1_741 39 144 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 144 248 2 19 72 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 144 248 (accept_3_2 37 144 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 36 144 248 4 9 36 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 144 248 (Polychromatic418967fa.accept_14_7_4_10_1_1351 35 144
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 144 248 2 17 72 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 144 248
  (Polychromatic418967fa.accept_15_3_9_8_1_3164 33 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 144 248 8 4 18 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 31 144 248 (accept_3_2 31 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30
  144 248 2 15 72 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 144 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 29 144 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 144 248 4 7 36 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 144 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 27
  144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 144 248 2 13 72 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 144 248 (accept_3_2 25
  144 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 144 248 8 3 18 31 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 144 248
  (Polychromatic418967fa.accept_27_23_9_5_1_13205 23 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 22 144 248 2 11 72 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 21 144 248 (Polychromatic418967fa.accept_14_7_4_10_1_1351 21 144 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 144 248 4 5 36 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 144 248 (accept_3_2 19 144 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 144 248 2 9 72 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 144 248
  (Polychromatic418967fa.accept_15_2_9_8_1_736 17 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 144 248 8 2 18 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 15 144 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 15 144 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 144 248 2 7 72 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 144 248 (accept_3_2 13 144 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 12 144 248 4 3 36 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 144 248 (Polychromatic418967fa.accept_23_11_6_18_1_8446 11 144
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 144 248 2 5 72 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 144 248
  (Polychromatic418967fa.accept_10_9_4_8_1_741 9 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 144 248 8 1 18 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 144 248 (accept_3_2 7 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 144
  248 2 3 72 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  144 248 (Polychromatic418967fa.accept_11_5_1_6_1_774 5 144 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 144 248 4 1 36 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 3 144 248 (Polychromatic418967fa.accept_15_3_9_8_1_3164 3 144 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 144 248 2 1 72 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 144 248 (accept_3_2 1 144 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 144
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 106 143 248 (Eq.refl Bool.true) (allA_succ_of_accept 105 143 248
  (Polychromatic418967fa.accept_6_3_5_2_1_12 105 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 143 248 (Polychromatic418967fa.accept_14_6_3_10_1_3905 104 143 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 143 248 (accept_3_2 103 143 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 102 143 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 102 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 143 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 101 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 143 248 (accept_3_2 100 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 99 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 143 248 (Polychromatic418967fa.accept_12_2_11_8_1_504 98 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 143 248 (accept_3_2 97 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 143 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 96 143 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 143 248
  (Polychromatic418967fa.accept_10_5_3_8_1_1165 95 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 143 248 (accept_3_2 94 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 93 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 143 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 92 143 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 143 248 (accept_3_2 91 143 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 143 248 (Polychromatic418967fa.accept_14_6_3_10_1_3905 90 143 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 143 248
  (Polychromatic418967fa.accept_16_9_15_8_1_3425 89 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 143 248 (accept_3_2 88 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 87 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 143 248 (Polychromatic418967fa.accept_10_6_3_8_1_1660 86 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 143 248 (accept_3_2 85 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 143 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 84 143 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 143 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 83 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 143 248 (accept_3_2 82 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 81 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 143 248 (Polychromatic418967fa.accept_19_4_10_1_1_2776 80 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 143 248 (accept_3_2 79 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 143 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 78 143 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 143 248
  (Polychromatic418967fa.accept_14_7_3_10_1_1364 77 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 143 248 (accept_3_2 76 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 75 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 143 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 74 143 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 143 248 (accept_3_2 73 143 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 143 248 (Polychromatic418967fa.accept_28_16_3_24_1_15019 72 143 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 143 248
  (Polychromatic418967fa.accept_10_1_3_8_1_136 71 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 143 248 (accept_3_2 70 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 69 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 143 248 (Polychromatic418967fa.accept_16_4_15_8_1_2413 68 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 143 248 (accept_3_2 67 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 143 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 66 143 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 143 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 65 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 143 248 (accept_3_2 64 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 143 248 (Polychromatic418967fa.accept_12_2_11_8_1_504 62 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 143 248 (accept_3_2 61 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 143 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 60 143 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 143 248
  (Polychromatic418967fa.accept_22_15_11_6_1_15018 59 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 143 248 (accept_3_2 58 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 143 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 143 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 56 143 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 143 248 (accept_3_2 55 143 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 143 248
  (Polychromatic418967fa.accept_17_3_7_10_1_3948 54 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 143 248 (Polychromatic418967fa.accept_20_13_3_8_1_4865 53 143 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 143 248 (accept_3_2 52 143 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 51 143 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 143 248 (Polychromatic418967fa.accept_12_2_11_8_1_504
  50 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 143 248 (accept_3_2 49
  143 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 143 248
  (Polychromatic418967fa.accept_9_3_8_5_1_65 48 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 143 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 47 143 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 143 248 (accept_3_2 46 143 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 143 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 143 248
  (Polychromatic418967fa.accept_16_12_15_8_1_4586 44 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 143 248 (accept_3_2 43 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 143 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 42 143 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 143 248 (Polychromatic418967fa.accept_10_1_3_8_1_136 41 143
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 143 248 (accept_3_2 40 143
  248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 143 248
  (Polychromatic418967fa.accept_6_3_5_2_1_12 39 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 143 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 38 143 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 143 248 (accept_3_2 37 143 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 143 248 (Polychromatic418967fa.accept_10_6_3_8_1_1660 36 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 143 248
  (Polychromatic418967fa.accept_10_5_3_8_1_1165 35 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 143 248 (accept_3_2 34 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 143 248 (Polychromatic418967fa.accept_19_13_10_1_1_8236 32 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 143 248 (accept_3_2 31 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 143 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 30 143 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 143 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 29 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 143 248 (accept_3_2 28 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 143 248 (Polychromatic418967fa.accept_10_6_3_8_1_1660 26 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 143 248 (accept_3_2 25 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 143 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 24 143 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 143 248
  (Polychromatic418967fa.accept_16_7_15_8_1_278 23 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 143 248 (accept_3_2 22 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 143 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 20 143 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 143 248 (accept_3_2 19 143 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 143 248 (Polychromatic418967fa.accept_17_1_7_10_1_1835 18 143 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 143 248
  (Polychromatic418967fa.accept_16_1_15_8_1_2411 17 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 143 248 (accept_3_2 16 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 143 248 (Polychromatic418967fa.accept_12_2_11_8_1_504 14 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 143 248 (accept_3_2 13 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 143 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 12 143 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 143 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 11 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 143 248 (accept_3_2 10 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 143 248 (Polychromatic418967fa.accept_28_8_3_24_1_15017 8 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 143 248 (accept_3_2 7 143 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 143 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 6 143 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 143 248
  (Polychromatic418967fa.accept_10_5_3_8_1_1165 5 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 143 248 (accept_3_2 4 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  143 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 143 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 143 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 2 143 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 143 248 (accept_3_2 1 143 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 143
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 107 142 248 (Eq.refl Bool.true) (allA_of_3_0 107 142 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 108 141 248 (Eq.refl Bool.true) (allA_succ_of_accept 107 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 107 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 141 248 (accept_3_2 106 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 141 248 (Polychromatic418967fa.accept_25_5_16_23_1_15016 105 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 104 141 248 (Polychromatic418967fa.accept_15_14_6_8_1_1410 104 141 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 141 248 (accept_3_2 103 141 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 141 248 (Polychromatic418967fa.accept_7_4_1_3_1_277
  102 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 101 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 141 248 (accept_3_2 100 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 141 248 (Polychromatic418967fa.accept_10_9_1_8_1_755 99 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 141 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 98 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 141 248 (accept_3_2 97 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 141 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 96 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 95 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 141 248 (accept_3_2 94 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 141 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 93 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 141 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 92 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 141 248 (accept_3_2 91 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 141 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 90 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 89 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 141 248 (accept_3_2 88 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 141 248 (Polychromatic418967fa.accept_13_9_11_1_1_1375 87 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 141 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 86 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 141 248 (accept_3_2 85 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 141 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 84 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 83 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 141 248 (accept_3_2 82 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 141 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 81 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 141 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 80 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 141 248 (accept_3_2 79 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 141 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 78 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 77 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 141 248 (accept_3_2 76 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 141 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 75 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 141 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 74 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 141 248 (accept_3_2 73 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 141 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 72 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 71 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 141 248 (accept_3_2 70 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 141 248 (Polychromatic418967fa.accept_10_9_1_8_1_755 69 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 141 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 68 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 141 248 (accept_3_2 67 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 141 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 66 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 65 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 141 248 (accept_3_2 64 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 141 248 (Polychromatic418967fa.accept_10_3_1_8_1_132 63 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 141 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 62 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 141 248 (accept_3_2 61 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 141 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 60 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 59 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 141 248 (accept_3_2 58 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 141 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 57 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 141 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 56 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 141 248 (accept_3_2 55 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 141 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 54 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 53 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 141 248 (accept_3_2 52 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 141 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 51 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 141 248 (Polychromatic418967fa.accept_19_12_8_1_1_11059 50 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 141 248 (accept_3_2 49 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 141 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 48 141 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 47 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 141 248 (accept_3_2 46 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 141 248 (Polychromatic418967fa.accept_19_7_8_1_1_4028 45 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 141 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 44 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 141 248 (accept_3_2 43 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 141 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 42 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 41 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 141 248 (accept_3_2 40 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 141 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 39 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 141 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 38 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 141 248 (accept_3_2 37 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 141 248 (Polychromatic418967fa.accept_11_3_9_6_1_105 36 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 35 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 141 248 (accept_3_2 34 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 141 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 33 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 141 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 32 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 141 248 (accept_3_2 31 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 141 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 30 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 29 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 141 248 (accept_3_2 28 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 141 248 (Polychromatic418967fa.accept_16_11_13_8_1_1578 27 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 141 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 26 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 141 248 (accept_3_2 25 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 141 248 (Polychromatic418967fa.accept_21_3_15_17_1_7487 24 141 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 23 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 141 248 (accept_3_2 22 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 141 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 21 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 141 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 20 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 141 248 (accept_3_2 19 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 141 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 18 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 17 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 141 248 (accept_3_2 16 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 141 248 (Polychromatic418967fa.accept_17_15_5_10_1_5145 15 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 141 248 (Polychromatic418967fa.accept_11_3_9_6_1_105 14 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 141 248 (accept_3_2 13 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 141 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 12 141 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 11 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 141 248 (accept_3_2 10 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  141 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 9 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 141 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 8 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 141 248 (accept_3_2 7 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 141 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 6 141 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 141 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 5 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 141 248 (accept_3_2 4 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  141 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 3 141 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 141 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 2 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 141 248 (accept_3_2 1 141 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 141
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 109 140 248 (Eq.refl Bool.true) (allA_succ_of_gcd 108 140 248 4 27 35 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 140 248
  (Polychromatic418967fa.accept_16_11_12_8_1_1592 107 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 106 140 248 2 53 70 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 105 140 248 (Polychromatic418967fa.accept_16_9_12_8_1_1554 105 140 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 140 248 4 26 35 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 140 248 (accept_3_2
  103 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 140 248 2 51 70 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 140 248
  (Polychromatic418967fa.accept_15_11_5_8_1_3157 101 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 100 140 248 4 25 35 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 99 140 248 (Polychromatic418967fa.accept_16_3_12_8_1_808 99 140 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 140 248 2 49 70 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 140 248 (accept_3_2 97 140 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 140 248 4 24 35 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 140 248
  (Polychromatic418967fa.accept_13_4_10_1_1_1390 95 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 140 248 2 47 70 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 140 248 (Polychromatic418967fa.accept_15_3_5_8_1_1387 93 140 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 140 248 4 23 35 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 140 248 (accept_3_2 91 140 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 140 248 2 45 70 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 140 248
  (Polychromatic418967fa.accept_13_11_10_1_1_1409 89 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 88 140 248 4 22 35 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 87 140 248 (Polychromatic418967fa.accept_13_9_10_1_1_1389 87 140 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 140 248 2 43 70 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 140 248 (accept_3_2 85 140 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 140 248 4 21 35 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 140 248
  (Polychromatic418967fa.accept_16_3_12_8_1_808 83 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 140 248 2 41 70 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 140 248 (Polychromatic418967fa.accept_16_1_12_8_1_2405 81 140 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 140 248 4 20 35 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 140 248 (accept_3_2 79 140 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 140 248 2 39 70 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 140 248
  (Polychromatic418967fa.accept_16_13_12_8_1_2451 77 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 76 140 248 4 19 35 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 75 140 248 (Polychromatic418967fa.accept_16_11_12_8_1_1592 75 140 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 140 248 2 37 70 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 140 248 (accept_3_2 73
  140 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 140 248 4 18 35 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 140 248
  (Polychromatic418967fa.accept_15_11_5_8_1_3157 71 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 140 248 2 35 70 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 140 248 (Polychromatic418967fa.accept_11_3_8_6_1_788 69 140 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 140 248 4 17 35 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 140 248 (accept_3_2 67 140 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 140 248 2 33 70 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 140 248 (Polychromatic418967fa.accept_16_1_12_8_1_2405
  65 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 140 248 4 16 35 62
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 140 248
  (Polychromatic418967fa.accept_13_11_10_1_1_1409 63 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 62 140 248 2 31 70 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 61 140 248 (accept_3_2 61 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 140 248 4 15 35 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 140 248 (Polychromatic418967fa.accept_15_14_5_8_1_3175 59 140 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 140 248 2 29 70 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 140 248
  (Polychromatic418967fa.accept_15_12_5_8_1_5247 57 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 140 248 4 14 35 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 140 248 (accept_3_2 55 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 140 248 2 27 70 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 140 248 (Polychromatic418967fa.accept_16_5_12_8_1_2521 53 140 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 140 248 4 13 35 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 140 248
  (Polychromatic418967fa.accept_16_3_12_8_1_808 51 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 140 248 2 25 70 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 140 248 (accept_3_2 49 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 140 248 4 12 35 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 140 248 (Polychromatic418967fa.accept_11_3_8_6_1_788 47 140 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 140 248 2 23 70 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 140 248
  (Polychromatic418967fa.accept_16_13_12_8_1_2451 45 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 44 140 248 4 11 35 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 43 140 248 (accept_3_2 43 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 140 248 2 21 70 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 140 248 (Polychromatic418967fa.accept_15_11_5_8_1_3157 41 140 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 140 248 4 10 35 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 140 248
  (Polychromatic418967fa.accept_16_7_12_8_1_2450 39 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 140 248 2 19 70 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 140 248 (accept_3_2 37 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 140 248 4 9 35 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 140 248 (Polychromatic418967fa.accept_13_9_10_1_1_1389 35 140 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 140 248 2 17 70 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 140 248 (Polychromatic418967fa.accept_15_3_5_8_1_1387
  33 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 140 248 4 8 35 62
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 140 248
  (accept_3_2 31 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 140 248 2 15 70 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 140 248
  (Polychromatic418967fa.accept_15_14_5_8_1_3175 29 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 140 248 4 7 35 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 140 248 (Polychromatic418967fa.accept_15_12_5_8_1_5247 27 140 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 140 248 2 13 70 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 140 248 (accept_3_2 25 140 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 24 140 248 4 6 35 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 140 248 (Polychromatic418967fa.accept_16_7_12_8_1_2450 23 140
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 140 248 2 11 70 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 140 248
  (Polychromatic418967fa.accept_16_5_12_8_1_2521 21 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 140 248 4 5 35 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 140 248 (accept_3_2 19 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18
  140 248 2 9 70 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 140 248 (Polychromatic418967fa.accept_13_4_10_1_1_1390 17 140 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 140 248 4 4 35 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 140 248
  (Polychromatic418967fa.accept_16_15_12_8_1_4585 15 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 14 140 248 2 7 70 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 13 140 248 (accept_3_2 13 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 140 248 4 3 35 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 140 248 (Polychromatic418967fa.accept_13_11_10_1_1_1409 11 140 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 140 248 2 5 70 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 140 248
  (Polychromatic418967fa.accept_13_9_10_1_1_1389 9 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 140 248 4 2 35 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 140 248 (accept_3_2 7 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 140
  248 2 3 70 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  140 248 (Polychromatic418967fa.accept_16_5_12_8_1_2521 5 140 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 140 248 4 1 35 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 3 140 248 (Polychromatic418967fa.accept_11_3_8_6_1_788 3 140 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 140 248 2 1 70 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 140 248 (accept_3_2 1 140 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 140
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 110 139 248 (Eq.refl Bool.true) (allA_of_3_0 110 139 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 111 138 248 (Eq.refl Bool.true) (allA_succ_of_gcd 110 138 248 2 55 69 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 138 248 (accept_3_2 109 138 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 138 248 2 54 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 138 248 (Polychromatic418967fa.accept_7_2_5_3_1_98
  107 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 138 248 2 53 69 124
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 138 248
  (Polychromatic418967fa.accept_9_6_3_5_1_240 105 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 138 248 2 52 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 138 248 (accept_3_2 103 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 138 248 2 51 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 138 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 101 138 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 138 248 2 50 69 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 138 248
  (Polychromatic418967fa.accept_7_1_5_3_1_268 99 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 138 248 2 49 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 138 248 (accept_3_2 97 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 138 248 2 48 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 138 248 (Polychromatic418967fa.accept_15_5_3_8_1_748 95 138 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 138 248 2 47 69 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 138 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 93 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 138 248 2 46 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 138 248 (accept_3_2 91 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 138 248 2 45 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 138 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 89 138 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 138 248 2 44 69 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 138 248
  (Polychromatic418967fa.accept_9_6_3_5_1_240 87 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 138 248 2 43 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 138 248 (accept_3_2 85 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 138 248 2 42 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 138 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 83 138 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 138 248 2 41 69 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 138 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 81 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 138 248 2 40 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 138 248 (accept_3_2 79 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 138 248 2 39 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 138 248 (Polychromatic418967fa.accept_13_12_8_1_1_825 77 138 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 138 248 2 38 69 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 138 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 75 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 138 248 2 37 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 138 248 (accept_3_2 73 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 138 248 2 36 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 138 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 71 138 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 138 248 2 35 69 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 138 248
  (Polychromatic418967fa.accept_9_6_3_5_1_240 69 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 138 248 2 34 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 138 248 (accept_3_2 67 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 138 248 2 33 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 138 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 65 138 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 138 248 2 32 69 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 138 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 63 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 138 248 2 31 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 138 248 (accept_3_2 61 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 138 248 2 30 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 138 248 (Polychromatic418967fa.accept_13_7_8_1_1_2145 59 138 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 138 248 2 29 69 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 138 248
  (Polychromatic418967fa.accept_7_1_5_3_1_268 57 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 138 248 2 28 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 138 248 (accept_3_2 55 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 138 248 2 27 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 138 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 53 138 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 138 248 2 26 69 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 138 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 51 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 138 248 2 25 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 138 248 (accept_3_2 49 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 138 248 2 24 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 138 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 47 138 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 138 248 2 23 69 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 138 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 45 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 138 248 2 22 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 138 248 (accept_3_2 43 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 138 248 2 21 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 138 248 (Polychromatic418967fa.accept_15_11_3_8_1_750 41 138 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 138 248 2 20 69 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 138 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 39 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 138 248 2 19 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 138 248 (accept_3_2 37 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 138 248 2 18 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 138 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 35 138 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 138 248 2 17 69 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 138 248
  (Polychromatic418967fa.accept_9_6_3_5_1_240 33 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 138 248 2 16 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 138 248 (accept_3_2 31 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 138 248 2 15 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 138 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 29 138 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 138 248 2 14 69 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 138 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 27 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 138 248 2 13 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 138 248 (accept_3_2 25 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 138 248 2 12 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 138 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 23 138 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 138 248 2 11 69 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 138 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 21 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 138 248 2 10 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 138 248 (accept_3_2 19 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 138 248 2 9 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 138 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 17 138 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 138 248 2 8 69 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 138 248
  (Polychromatic418967fa.accept_7_1_5_3_1_268 15 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 138 248 2 7 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 138 248 (accept_3_2 13 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 138 248 2 6 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 138 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 11 138 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 138 248 2 5 69 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 138 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 9 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 138 248 2 4 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 138 248 (accept_3_2 7 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 138
  248 2 3 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  138 248 (Polychromatic418967fa.accept_13_5_8_1_1_2161 5 138 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 138 248 2 2 69 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 138 248 (Polychromatic418967fa.accept_12_3_6_8_1_969 3 138 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 138 248 2 1 69 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 138 248 (accept_3_2 1 138 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 138
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 112 137 248 (Eq.refl Bool.true) (allA_succ_of_accept 111 137 248
  (Polychromatic418967fa.accept_6_3_5_2_1_12 111 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 137 248 (Polychromatic418967fa.accept_12_2_5_8_1_159 110 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 137 248 (accept_3_2 109 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 108 137 248 (Polychromatic418967fa.accept_16_12_9_8_1_2508 108 137 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 137 248
  (Polychromatic418967fa.accept_9_8_2_5_1_237 107 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 137 248 (accept_3_2 106 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 105 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 137 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 104 137 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 137 248 (accept_3_2 103 137 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 137 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 102 137
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 137 248
  (Polychromatic418967fa.accept_25_1_12_23_1_5960 101 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 137 248 (accept_3_2 100 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 99 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 137 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 98 137 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 137 248 (accept_3_2 97 137 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 137 248 (Polychromatic418967fa.accept_9_6_2_5_1_506
  96 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 137 248
  (Polychromatic418967fa.accept_10_5_7_8_1_1176 95 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 137 248 (accept_3_2 94 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 93 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 137 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 92 137 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 137 248 (accept_3_2 91 137 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 137 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 90 137 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 137 248
  (Polychromatic418967fa.accept_9_8_2_5_1_237 89 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 137 248 (accept_3_2 88 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 87 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 137 248 (Polychromatic418967fa.accept_12_2_5_8_1_159 86 137 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 137 248 (accept_3_2 85 137 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 137 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 84 137 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 137 248
  (Polychromatic418967fa.accept_7_6_4_3_1_266 83 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 137 248 (accept_3_2 82 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 81 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 137 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 80 137 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 137 248 (accept_3_2 79 137 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 137 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 78 137 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 137 248
  (Polychromatic418967fa.accept_14_7_11_10_1_2155 77 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 137 248 (accept_3_2 76 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 75 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 137 248 (Polychromatic418967fa.accept_12_2_5_8_1_159 74 137
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 137 248 (accept_3_2 73 137
  248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 137 248
  (Polychromatic418967fa.accept_19_15_4_1_1_4060 72 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 137 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 71 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 137 248 (accept_3_2 70 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 69 137 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 137 248 (Polychromatic418967fa.accept_13_3_7_1_1_334
  68 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 137 248 (accept_3_2 67
  137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 137 248
  (Polychromatic418967fa.accept_9_3_2_5_1_234 66 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 137 248 (Polychromatic418967fa.accept_10_5_7_8_1_1176 65 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 137 248 (accept_3_2 64 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 137 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 137 248 (Polychromatic418967fa.accept_7_6_4_3_1_266
  62 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 137 248 (accept_3_2 61
  137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 137 248
  (Polychromatic418967fa.accept_9_6_2_5_1_506 60 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 137 248 (Polychromatic418967fa.accept_10_9_7_8_1_1184 59 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 137 248 (accept_3_2 58 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 137 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 137 248 (Polychromatic418967fa.accept_11_1_5_6_1_397
  56 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 137 248 (accept_3_2 55
  137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 137 248
  (Polychromatic418967fa.accept_11_10_5_6_1_1842 54 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 137 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 53 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 137 248 (accept_3_2 52 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 51 137 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 137 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 50
  137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 137 248 (accept_3_2 49
  137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 137 248
  (Polychromatic418967fa.accept_7_6_4_3_1_266 48 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 137 248 (Polychromatic418967fa.accept_13_8_7_1_1_1385 47 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 137 248 (accept_3_2 46 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 137 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 137 248 (Polychromatic418967fa.accept_9_8_2_5_1_237
  44 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 137 248 (accept_3_2 43
  137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 137 248
  (Polychromatic418967fa.accept_9_6_2_5_1_506 42 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 137 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 41 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 137 248 (accept_3_2 40 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 137 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 137 248 (Polychromatic418967fa.accept_12_2_5_8_1_159
  38 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 137 248 (accept_3_2 37
  137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 137 248
  (Polychromatic418967fa.accept_7_1_4_3_1_21 36 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 137 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 35 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 137 248 (accept_3_2 34 137 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 137 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 137 248
  (Polychromatic418967fa.accept_11_10_5_6_1_1842 32 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 137 248 (accept_3_2 31 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 137 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 30 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 137 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 29 137 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 137 248 (accept_3_2 28 137 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 137 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 137 248
  (Polychromatic418967fa.accept_9_8_2_5_1_237 26 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 137 248 (accept_3_2 25 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 137 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 24 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 137 248 (Polychromatic418967fa.accept_11_1_5_6_1_397 23 137 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 137 248 (accept_3_2 22 137 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 137 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 137 248
  (Polychromatic418967fa.accept_7_6_4_3_1_266 20 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 137 248 (accept_3_2 19 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 137 248 (Polychromatic418967fa.accept_25_18_12_23_1_11568 18 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 17 137 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 17 137 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 137 248 (accept_3_2 16 137 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 137 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 137 248
  (Polychromatic418967fa.accept_12_2_5_8_1_159 14 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 137 248 (accept_3_2 13 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 137 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 12 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 137 248 (Polychromatic418967fa.accept_13_11_7_1_1_1386 11 137 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 137 248 (accept_3_2 10 137 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 137 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 137 248
  (Polychromatic418967fa.accept_7_1_4_3_1_21 8 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 137 248 (accept_3_2 7 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  137 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 6 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 137 248 (Polychromatic418967fa.accept_10_5_7_8_1_1176 5 137 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 137 248 (accept_3_2 4 137 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 137 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 137 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 137 248
  (Polychromatic418967fa.accept_12_2_5_8_1_159 2 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 137 248 (accept_3_2 1 137 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 137
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 113 136 248 (Eq.refl Bool.true) (allA_of_3_0 113 136 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 114 135 248 (Eq.refl Bool.true) (allA_succ_of_accept 113 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 113 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 135 248 (accept_3_2 112 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 135 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 111 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 135 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 110 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 135 248 (accept_3_2 109 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 135 248 (Polychromatic418967fa.accept_11_9_3_6_1_797 108 135
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 107 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 135 248 (accept_3_2 106 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 135 248 (Polychromatic418967fa.accept_16_9_7_8_1_1588 105 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 135 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 104 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 135 248 (accept_3_2 103 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 135 248 (Polychromatic418967fa.accept_10_2_5_8_1_139 102 135
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 101 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 135 248 (accept_3_2 100 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 135 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 99 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 135 248 (Polychromatic418967fa.accept_19_3_2_1_1_11068 98 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 135 248 (accept_3_2 97 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 135 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 96 135 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 95 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 135 248 (accept_3_2 94 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 135 248 (Polychromatic418967fa.accept_10_3_5_8_1_1132 93 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 135 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 92 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 135 248 (accept_3_2 91 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 135 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 90 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 89 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 135 248 (accept_3_2 88 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 135 248 (Polychromatic418967fa.accept_10_7_5_8_1_1167 87 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 135 248 (Polychromatic418967fa.accept_11_9_3_6_1_797 86 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 135 248 (accept_3_2 85 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 135 248 (Polychromatic418967fa.accept_13_6_5_1_1_834 84 135
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 83 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 135 248 (accept_3_2 82 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 135 248 (Polychromatic418967fa.accept_13_3_5_1_1_2144 81 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 135 248 (Polychromatic418967fa.accept_22_14_3_6_1_10517 80 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 135 248 (accept_3_2 79 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 135 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 78 135 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 77 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 135 248 (accept_3_2 76 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 135 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 75 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 135 248 (Polychromatic418967fa.accept_11_8_3_6_1_1855 74 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 135 248 (accept_3_2 73 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 135 248 (Polychromatic418967fa.accept_10_2_5_8_1_139 72 135
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 71 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 135 248 (accept_3_2 70 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 135 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 69 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 135 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 68 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 135 248 (accept_3_2 67 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 135 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 66 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 65 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 135 248 (accept_3_2 64 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 135 248 (Polychromatic418967fa.accept_10_3_5_8_1_1132 63 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 135 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 62 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 135 248 (accept_3_2 61 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 135 248 (Polychromatic418967fa.accept_13_8_5_1_1_1381 60 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 59 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 135 248 (accept_3_2 58 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 135 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 57 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 135 248 (Polychromatic418967fa.accept_13_4_5_1_1_833 56 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 135 248 (accept_3_2 55 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 135 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 54 135 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 53 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 135 248 (accept_3_2 52 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 135 248 (Polychromatic418967fa.accept_13_12_5_1_1_1383 51 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 135 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 50 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 135 248 (accept_3_2 49 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 135 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 48 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 47 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 135 248 (accept_3_2 46 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 135 248 (Polychromatic418967fa.accept_13_6_5_1_1_834 45 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 135 248 (Polychromatic418967fa.accept_16_12_7_8_1_1589 44 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 135 248 (accept_3_2 43 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 135 248 (Polychromatic418967fa.accept_10_2_5_8_1_139 42 135
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 41 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 135 248 (accept_3_2 40 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 135 248 (Polychromatic418967fa.accept_18_3_9_14_1_2219 39 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 135 248 (Polychromatic418967fa.accept_13_12_5_1_1_1383 38 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 135 248 (accept_3_2 37 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 135 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 36 135 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 35 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 135 248 (accept_3_2 34 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 135 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 33 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 135 248 (Polychromatic418967fa.accept_10_2_5_8_1_139 32 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 135 248 (accept_3_2 31 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 135 248 (Polychromatic418967fa.accept_11_8_3_6_1_1855 30 135
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 29 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 135 248 (accept_3_2 28 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 135 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 27 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 135 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 26 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 135 248 (accept_3_2 25 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 135 248 (Polychromatic418967fa.accept_17_7_16_10_1_1849 24 135 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 23 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 135 248 (accept_3_2 22 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 135 248 (Polychromatic418967fa.accept_13_8_5_1_1_1381 21 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 135 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 20 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 135 248 (accept_3_2 19 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 135 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 18 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 17 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 135 248 (accept_3_2 16 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 135 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 15 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 135 248 (Polychromatic418967fa.accept_19_14_2_1_1_8308 14 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 135 248 (accept_3_2 13 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 135 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 12 135 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 11 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 135 248 (accept_3_2 10 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  135 248 (Polychromatic418967fa.accept_11_9_3_6_1_797 9 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 135 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 8 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 135 248 (accept_3_2 7 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 135 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 6 135 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 135 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 5 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 135 248 (accept_3_2 4 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  135 248 (Polychromatic418967fa.accept_10_3_5_8_1_1132 3 135 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 135 248 (Polychromatic418967fa.accept_10_2_5_8_1_139 2 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 135 248 (accept_3_2 1 135 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 135
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 115 134 248 (Eq.refl Bool.true) (allA_succ_of_gcd 114 134 248 2 57 67 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 134 248
  (Polychromatic418967fa.accept_12_5_2_8_1_172 113 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 134 248 2 56 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 134 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 111 134 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 134 248 2 55 67 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 134 248 (accept_3_2 109 134 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 134 248 2 54 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 134 248 (Polychromatic418967fa.accept_7_2_1_3_1_102
  107 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 134 248 2 53 67 124
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 134 248
  (Polychromatic418967fa.accept_9_6_8_5_1_837 105 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 134 248 2 52 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 134 248 (accept_3_2 103 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 134 248 2 51 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 134 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 101 134 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 134 248 2 50 67 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 134 248
  (Polychromatic418967fa.accept_10_9_4_8_1_741 99 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 134 248 2 49 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 134 248 (accept_3_2 97 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 134 248 2 48 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 134 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 95 134 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 134 248 2 47 67 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 134 248
  (Polychromatic418967fa.accept_7_2_1_3_1_102 93 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 134 248 2 46 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 134 248 (accept_3_2 91 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 134 248 2 45 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 134 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 89 134 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 134 248 2 44 67 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 134 248
  (Polychromatic418967fa.accept_9_6_8_5_1_837 87 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 134 248 2 43 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 134 248 (accept_3_2 85 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 134 248 2 42 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 134 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 83 134 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 134 248 2 41 67 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 134 248
  (Polychromatic418967fa.accept_7_4_1_3_1_277 81 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 134 248 2 40 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 134 248 (accept_3_2 79 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 134 248 2 39 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 134 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 77 134 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 134 248 2 38 67 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 134 248
  (Polychromatic418967fa.accept_7_5_1_3_1_103 75 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 134 248 2 37 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 134 248 (accept_3_2 73 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 134 248 2 36 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 134 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 71 134 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 134 248 2 35 67 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 134 248
  (Polychromatic418967fa.accept_9_6_8_5_1_837 69 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 134 248 2 34 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 134 248 (accept_3_2 67 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 134 248 2 33 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 134 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 65 134 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 134 248 2 32 67 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 134 248
  (Polychromatic418967fa.accept_20_3_14_8_1_12152 63 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 62 134 248 2 31 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 61 134 248 (accept_3_2 61 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 134 248 2 30 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 134 248 (Polychromatic418967fa.accept_10_9_4_8_1_741 59 134 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 134 248 2 29 67 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 134 248
  (Polychromatic418967fa.accept_9_3_8_5_1_65 57 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 134 248 2 28 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 134 248 (accept_3_2 55 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 134 248 2 27 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 134 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 53 134 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 134 248 2 26 67 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 134 248
  (Polychromatic418967fa.accept_7_2_1_3_1_102 51 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 134 248 2 25 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 134 248 (accept_3_2 49 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 134 248 2 24 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 134 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 47 134 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 134 248 2 23 67 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 134 248
  (Polychromatic418967fa.accept_20_5_14_8_1_6391 45 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 134 248 2 22 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 134 248 (accept_3_2 43 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 134 248 2 21 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 134 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 41 134 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 134 248 2 20 67 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 134 248
  (Polychromatic418967fa.accept_7_4_1_3_1_277 39 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 134 248 2 19 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 134 248 (accept_3_2 37 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 134 248 2 18 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 134 248 (Polychromatic418967fa.accept_12_11_2_8_1_511 35 134 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 134 248 2 17 67 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 134 248
  (Polychromatic418967fa.accept_7_5_1_3_1_103 33 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 134 248 2 16 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 134 248 (accept_3_2 31 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 134 248 2 15 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 134 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 29 134 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 134 248 2 14 67 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 134 248
  (Polychromatic418967fa.accept_23_4_19_18_1_15015 27 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 26 134 248 2 13 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 25 134 248 (accept_3_2 25 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 134 248 2 12 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 134 248 (Polychromatic418967fa.accept_7_2_1_3_1_102 23 134 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 134 248 2 11 67 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 134 248
  (Polychromatic418967fa.accept_9_3_8_5_1_65 21 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 134 248 2 10 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 134 248 (accept_3_2 19 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 134 248 2 9 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 134 248 (Polychromatic418967fa.accept_12_5_2_8_1_172 17 134 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 134 248 2 8 67 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 134 248
  (Polychromatic418967fa.accept_9_6_8_5_1_837 15 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 134 248 2 7 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 134 248 (accept_3_2 13 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 134 248 2 6 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 134 248 (Polychromatic418967fa.accept_7_4_1_3_1_277 11 134 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 134 248 2 5 67 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 134 248
  (Polychromatic418967fa.accept_7_2_1_3_1_102 9 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 134 248 2 4 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 134 248 (accept_3_2 7 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 134
  248 2 3 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  134 248 (Polychromatic418967fa.accept_7_5_1_3_1_103 5 134 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 134 248 2 2 67 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 134 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 3 134 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 134 248 2 1 67 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 134 248 (accept_3_2 1 134 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 134
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 116 133 248 (Eq.refl Bool.true) (allA_of_3_0 116 133 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 117 132 248 (Eq.refl Bool.true) (allA_succ_of_gcd 116 132 248 4 29 33 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 132 248 (accept_3_2 115 132 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 114 132 248 2 57 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 132 248 (Polychromatic418967fa.accept_13_9_2_1_1_813
  113 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 132 248 4 28 33 62
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 111 132 248
  (Polychromatic418967fa.accept_9_3_6_5_1_63 111 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 110 132 248 2 55 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 109 132 248 (accept_3_2 109 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 132 248 4 27 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 132 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 107 132 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 132 248 2 53 66 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 132 248
  (Polychromatic418967fa.accept_10_5_2_8_1_135 105 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 132 248 4 26 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 132 248 (accept_3_2 103 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 132 248 2 51 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 132 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 101 132 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 132 248 4 25 33 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 132 248
  (Polychromatic418967fa.accept_16_3_4_8_1_3450 99 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 132 248 2 49 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 132 248 (accept_3_2 97 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 132 248 4 24 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 132 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 95 132 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 132 248 2 47 66 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 132 248
  (Polychromatic418967fa.accept_7_2_6_3_1_100 93 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 132 248 4 23 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 132 248 (accept_3_2 91 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 132 248 2 45 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 132 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 89 132 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 132 248 4 22 33 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 132 248
  (Polychromatic418967fa.accept_13_9_2_1_1_813 87 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 132 248 2 43 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 132 248 (accept_3_2 85 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 132 248 4 21 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 132 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 83 132 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 132 248 2 41 66 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 132 248
  (Polychromatic418967fa.accept_7_4_6_3_1_271 81 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 132 248 4 20 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 132 248 (accept_3_2 79 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 132 248 2 39 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 132 248 (Polychromatic418967fa.accept_13_12_2_1_1_2909 77 132 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 132 248 4 19 33 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 132 248
  (Polychromatic418967fa.accept_9_3_6_5_1_63 75 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 132 248 2 37 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 132 248 (accept_3_2 73 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 132 248 4 18 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 132 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 71 132 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 132 248 2 35 66 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 132 248
  (Polychromatic418967fa.accept_16_5_4_8_1_1560 69 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 132 248 4 17 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 132 248 (accept_3_2 67 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 132 248 2 33 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 132 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 65 132 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 132 248 4 16 33 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 132 248
  (Polychromatic418967fa.accept_15_3_12_8_1_738 63 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 132 248 2 31 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 132 248 (accept_3_2 61 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 132 248 4 15 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 132 248 (Polychromatic418967fa.accept_14_3_6_10_1_752 59 132 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 132 248 2 29 66 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 132 248
  (Polychromatic418967fa.accept_9_3_6_5_1_63 57 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 132 248 4 14 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 132 248 (accept_3_2 55 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 132 248 2 27 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 132 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 53 132 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 132 248 4 13 33 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 132 248
  (Polychromatic418967fa.accept_7_2_6_3_1_100 51 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 132 248 2 25 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 132 248 (accept_3_2 49 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 132 248 4 12 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 132 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 47 132 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 132 248 2 23 66 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 132 248
  (Polychromatic418967fa.accept_10_5_2_8_1_135 45 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 132 248 4 11 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 132 248 (accept_3_2 43 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 132 248 2 21 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 132 248 (Polychromatic418967fa.accept_15_11_12_8_1_739 41 132 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 132 248 4 10 33 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 132 248
  (Polychromatic418967fa.accept_7_4_6_3_1_271 39 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 132 248 2 19 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 132 248 (accept_3_2 37 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 132 248 4 9 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 132 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 35 132 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 132 248 2 17 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 132 248 (Polychromatic418967fa.accept_15_3_12_8_1_738
  33 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 132 248 4 8 33 62
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 132 248
  (accept_3_2 31 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 132 248 2 15 66 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 132 248
  (Polychromatic418967fa.accept_9_2_6_5_1_227 29 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 132 248 4 7 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 132 248 (Polychromatic418967fa.accept_16_11_4_8_1_3435 27 132 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 132 248 2 13 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 132 248 (accept_3_2 25 132 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 24 132 248 4 6 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 132 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 23 132 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 132 248 2 11 66 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 132 248
  (Polychromatic418967fa.accept_9_3_6_5_1_63 21 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 132 248 4 5 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 132 248 (accept_3_2 19 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18
  132 248 2 9 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 132 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 17 132 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 132 248 4 4 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 132 248 (Polychromatic418967fa.accept_10_5_2_8_1_135
  15 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 132 248 2 7 66 124
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 132 248
  (accept_3_2 13 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 132 248 4 3 33 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 132 248
  (Polychromatic418967fa.accept_7_4_6_3_1_271 11 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 132 248 2 5 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 132 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 9 132 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 132 248 4 2 33 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 132 248 (accept_3_2 7 132 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 6 132 248 2 3 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 132 248 (Polychromatic418967fa.accept_10_5_2_8_1_135 5 132 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 132 248 4 1 33 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 132 248
  (Polychromatic418967fa.accept_9_3_6_5_1_63 3 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 132 248 2 1 66 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 132 248 (accept_3_2 1 132 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 132
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 118 131 248 (Eq.refl Bool.true) (allA_succ_of_accept 117 131 248
  (Polychromatic418967fa.accept_6_3_5_2_1_12 117 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 116 131 248 (Polychromatic418967fa.accept_16_4_3_8_1_2486 116 131 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 131 248 (accept_3_2 115 131 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 114 131 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 114 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 131 248
  (Polychromatic418967fa.accept_7_1_5_3_1_268 113 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 131 248 (accept_3_2 112 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 111 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 131 248 (Polychromatic418967fa.accept_12_2_11_8_1_504 110 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 131 248 (accept_3_2 109 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 131 248 (Polychromatic418967fa.accept_15_3_11_8_1_4186 108
  131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 131 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 107 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 131 248 (accept_3_2 106 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 105 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 131 248 (Polychromatic418967fa.accept_11_5_10_6_1_793 104 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 131 248 (accept_3_2 103 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 131 248 (Polychromatic418967fa.accept_15_12_11_8_1_1392 102
  131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 131 248
  (Polychromatic418967fa.accept_16_5_3_8_1_4555 101 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 131 248 (accept_3_2 100 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 99 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 131 248 (Polychromatic418967fa.accept_12_2_11_8_1_504 98 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 131 248 (accept_3_2 97 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 131 248 (Polychromatic418967fa.accept_14_12_5_10_1_2130 96 131
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 131 248
  (Polychromatic418967fa.accept_15_5_11_8_1_1391 95 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 131 248 (accept_3_2 94 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 93 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 131 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 92 131 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 131 248 (accept_3_2 91 131 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 131 248 (Polychromatic418967fa.accept_17_5_12_10_1_3963 90 131 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 131 248
  (Polychromatic418967fa.accept_10_9_1_8_1_755 89 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 131 248 (accept_3_2 88 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 87 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 131 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 86 131 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 131 248 (accept_3_2 85 131 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 131 248 (Polychromatic418967fa.accept_16_4_3_8_1_2486 84 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 131 248
  (Polychromatic418967fa.accept_10_3_1_8_1_132 83 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 131 248 (accept_3_2 82 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 81 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 131 248 (Polychromatic418967fa.accept_15_5_11_8_1_1391 80 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 131 248 (accept_3_2 79 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 131 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 78 131 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 131 248
  (Polychromatic418967fa.accept_16_13_3_8_1_2422 77 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 131 248 (accept_3_2 76 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 75 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 131 248 (Polychromatic418967fa.accept_12_2_11_8_1_504 74 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 131 248 (accept_3_2 73 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 131 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 72 131 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 131 248
  (Polychromatic418967fa.accept_7_1_5_3_1_268 71 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 131 248 (accept_3_2 70 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 69 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 131 248 (Polychromatic418967fa.accept_14_12_5_10_1_2130 68 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 131 248 (accept_3_2 67 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 131 248 (Polychromatic418967fa.accept_19_9_17_1_1_8325 66 131
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 131 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 65 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 131 248 (accept_3_2 64 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 131 248 (Polychromatic418967fa.accept_12_2_11_8_1_504 62 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 131 248 (accept_3_2 61 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 131 248 (Polychromatic418967fa.accept_11_5_10_6_1_793 60 131
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 131 248
  (Polychromatic418967fa.accept_10_9_1_8_1_755 59 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 131 248 (accept_3_2 58 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 131 248 (Polychromatic418967fa.accept_17_5_12_10_1_3963 56 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 131 248 (accept_3_2 55 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 131 248 (Polychromatic418967fa.accept_14_12_5_10_1_2130 54 131
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 131 248
  (Polychromatic418967fa.accept_10_3_1_8_1_132 53 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 131 248 (accept_3_2 52 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 51 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 131 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 50 131 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 131 248 (accept_3_2 49 131 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 131 248 (Polychromatic418967fa.accept_15_3_11_8_1_4186 48 131 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 131 248
  (Polychromatic418967fa.accept_18_11_5_14_1_4560 47 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 131 248 (accept_3_2 46 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 131 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 131 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 44 131 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 131 248 (accept_3_2 43 131 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 131 248
  (Polychromatic418967fa.accept_15_12_11_8_1_1392 42 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 131 248 (Polychromatic418967fa.accept_19_3_17_1_1_781 41 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 131 248 (accept_3_2 40 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 131 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 131 248
  (Polychromatic418967fa.accept_11_5_10_6_1_793 38 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 131 248 (accept_3_2 37 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 131 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 36 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 131 248 (Polychromatic418967fa.accept_15_5_11_8_1_1391 35 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 131 248 (accept_3_2 34 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 131 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 131 248
  (Polychromatic418967fa.accept_21_11_5_17_1_760 32 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 131 248 (accept_3_2 31 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 131 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 30 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 131 248 (Polychromatic418967fa.accept_7_1_5_3_1_268 29 131 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 131 248 (accept_3_2 28 131 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 131 248
  (Polychromatic418967fa.accept_12_2_11_8_1_504 26 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 131 248 (accept_3_2 25 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 131 248 (Polychromatic418967fa.accept_26_24_1_14_1_15014 24 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 23 131 248 (Polychromatic418967fa.accept_7_2_5_3_1_98 23 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 131 248 (accept_3_2 22 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 131 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 131 248
  (Polychromatic418967fa.accept_15_5_11_8_1_1391 20 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 131 248 (accept_3_2 19 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 131 248 (Polychromatic418967fa.accept_15_3_11_8_1_4186 18 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 131 248 (Polychromatic418967fa.accept_20_17_11_8_1_4894 17 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 131 248 (accept_3_2 16 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 131 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 131 248
  (Polychromatic418967fa.accept_12_2_11_8_1_504 14 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 131 248 (accept_3_2 13 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 131 248 (Polychromatic418967fa.accept_14_12_5_10_1_2130 12 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 131 248 (Polychromatic418967fa.accept_16_11_3_8_1_4597 11 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 131 248 (accept_3_2 10 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 131 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 131 248
  (Polychromatic418967fa.accept_7_1_5_3_1_268 8 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 131 248 (accept_3_2 7 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  131 248 (Polychromatic418967fa.accept_17_6_12_10_1_7781 6 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 131 248 (Polychromatic418967fa.accept_11_5_10_6_1_793 5 131 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 131 248 (accept_3_2 4 131 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 131 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 131 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 131 248
  (Polychromatic418967fa.accept_7_2_5_3_1_98 2 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 131 248 (accept_3_2 1 131 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 131
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 119 130 248 (Eq.refl Bool.true) (allA_of_3_0 119 130 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 120 129 248 (Eq.refl Bool.true) (allA_succ_of_accept 119 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 119 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 129 248 (accept_3_2 118 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 129 248 (Polychromatic418967fa.accept_10_7_9_8_1_1135 117 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 129 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 116 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 129 248 (accept_3_2 115 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 129 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 114 129
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 113 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 129 248 (accept_3_2 112 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 129 248 (Polychromatic418967fa.accept_10_1_9_8_1_123 111 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 129 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 110 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 129 248 (accept_3_2 109 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 129 248 (Polychromatic418967fa.accept_15_3_9_8_1_3164 108 129
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 107 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 129 248 (accept_3_2 106 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 129 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 105 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 129 248 (Polychromatic418967fa.accept_10_4_9_8_1_125 104 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 129 248 (accept_3_2 103 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 129 248 (Polychromatic418967fa.accept_11_3_8_6_1_788 102 129
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 101 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 129 248 (accept_3_2 100 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 129 248 (Polychromatic418967fa.accept_13_8_12_1_1_4662 99 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 129 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 98 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 129 248 (accept_3_2 97 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 129 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 96 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 95 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 129 248 (accept_3_2 94 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 129 248 (Polychromatic418967fa.accept_13_2_12_1_1_343 93 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 129 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 92 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 129 248 (accept_3_2 91 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 129 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 90 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 89 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 129 248 (accept_3_2 88 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 129 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 87 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 129 248 (Polychromatic418967fa.accept_13_8_12_1_1_4662 86 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 129 248 (accept_3_2 85 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 129 248 (Polychromatic418967fa.accept_10_4_9_8_1_125 84 129
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 83 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 129 248 (accept_3_2 82 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 129 248 (Polychromatic418967fa.accept_10_1_9_8_1_123 81 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 129 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 80 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 129 248 (accept_3_2 79 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 129 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 78 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 77 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 129 248 (accept_3_2 76 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 129 248 (Polychromatic418967fa.accept_21_12_3_17_1_15013 75 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 74 129 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 74 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 129 248 (accept_3_2 73 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 129 248 (Polychromatic418967fa.accept_21_9_3_17_1_4365 72 129
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 71 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 129 248 (accept_3_2 70 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 129 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 69 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 129 248 (Polychromatic418967fa.accept_16_4_1_8_1_835 68 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 129 248 (accept_3_2 67 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 129 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 66 129
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 65 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 129 248 (accept_3_2 64 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 129 248 (Polychromatic418967fa.accept_13_11_12_1_1_2154 63 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 129 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 62 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 129 248 (accept_3_2 61 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 129 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 60 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 59 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 129 248 (accept_3_2 58 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 129 248 (Polychromatic418967fa.accept_10_7_9_8_1_1135 57 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 129 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 56 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 129 248 (accept_3_2 55 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 129 248 (Polychromatic418967fa.accept_10_4_9_8_1_125 54 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 53 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 129 248 (accept_3_2 52 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 129 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 51 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 129 248 (Polychromatic418967fa.accept_13_11_12_1_1_2154 50 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 129 248 (accept_3_2 49 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 129 248 (Polychromatic418967fa.accept_14_6_3_10_1_3905 48 129
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 47 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 129 248 (accept_3_2 46 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 129 248 (Polychromatic418967fa.accept_18_9_3_14_1_3361 45 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 129 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 44 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 129 248 (accept_3_2 43 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 129 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 42 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 41 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 129 248 (accept_3_2 40 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 129 248 (Polychromatic418967fa.accept_16_7_1_8_1_5796 39 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 129 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 38 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 129 248 (accept_3_2 37 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 129 248 (Polychromatic418967fa.accept_11_3_8_6_1_788 36 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 35 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 129 248 (accept_3_2 34 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 129 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 33 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 129 248 (Polychromatic418967fa.accept_15_2_9_8_1_736 32 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 129 248 (accept_3_2 31 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 129 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 30 129
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 29 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 129 248 (accept_3_2 28 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 129 248 (Polychromatic418967fa.accept_10_7_9_8_1_1135 27 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 129 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 26 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 129 248 (accept_3_2 25 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 129 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 24 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 23 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 129 248 (accept_3_2 22 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 129 248 (Polychromatic418967fa.accept_10_1_9_8_1_123 21 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 129 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 20 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 129 248 (accept_3_2 19 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 129 248 (Polychromatic418967fa.accept_12_6_9_8_1_165 18 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 17 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 129 248 (accept_3_2 16 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 129 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 15 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 129 248 (Polychromatic418967fa.accept_10_4_9_8_1_125 14 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 129 248 (accept_3_2 13 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 129 248 (Polychromatic418967fa.accept_16_12_1_8_1_5767 12 129
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 11 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 129 248 (accept_3_2 10 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  129 248 (Polychromatic418967fa.accept_16_9_1_8_1_5766 9 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 129 248 (Polychromatic418967fa.accept_9_8_3_5_1_241 8 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 129 248 (accept_3_2 7 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 129 248 (Polychromatic418967fa.accept_9_6_3_5_1_240 6 129 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 129 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 5 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 129 248 (accept_3_2 4 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  129 248 (Polychromatic418967fa.accept_11_3_8_6_1_788 3 129 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 129 248 (Polychromatic418967fa.accept_9_2_3_5_1_60 2 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 129 248 (accept_3_2 1 129 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 129
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 121 128 248 (Eq.refl Bool.true) (allA_succ_of_gcd 120 128 248 8 15 16 31 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 119 128 248
  (Polychromatic418967fa.accept_18_11_2_14_1_3351 119 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 118 128 248 2 59 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 117 128 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 117 128 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 116 128 248 4 29 32 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 128 248 (accept_3_2 115 128 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 114 128 248 2 57 64 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 128 248
  (Polychromatic418967fa.accept_7_1_2_3_1_257 113 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 128 248 8 14 16 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 128 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 111 128 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 128 248 2 55 64 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 128 248 (accept_3_2 109 128 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 128 248 4 27 32 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 128 248
  (Polychromatic418967fa.accept_9_8_2_5_1_237 107 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 128 248 2 53 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 105 128 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 105 128 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 128 248 8 13 16 31 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 128 248 (accept_3_2 103 128 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 128 248 2 51 64 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 128 248
  (Polychromatic418967fa.accept_13_10_11_1_1_2152 101 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 100 128 248 4 25 32 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 99 128 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 99 128 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 128 248 2 49 64 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 128 248 (accept_3_2 97 128 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 128 248 8 12 16 31 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 128 248
  (Polychromatic418967fa.accept_21_11_2_17_1_2975 95 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 94 128 248 2 47 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 93 128 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 93 128 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 128 248 4 23 32 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 128 248 (accept_3_2 91 128 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 128 248 2 45 64 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 128 248
  (Polychromatic418967fa.accept_7_5_2_3_1_106 89 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 128 248 8 11 16 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 128 248 (Polychromatic418967fa.accept_9_6_2_5_1_506 87 128 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 128 248 2 43 64 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 128 248 (accept_3_2 85 128 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 128 248 4 21 32 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 128 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 83
  128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 128 248 2 41 64 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 128 248
  (Polychromatic418967fa.accept_13_3_11_1_1_2122 81 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 128 248 8 10 16 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 128 248 (accept_3_2 79 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 128 248 2 39 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 128 248 (Polychromatic418967fa.accept_13_12_11_1_1_2920 77 128 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 128 248 4 19 32 62 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 128 248
  (Polychromatic418967fa.accept_7_5_2_3_1_106 75 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 128 248 2 37 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 128 248 (accept_3_2 73 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 128 248 8 9 16 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 128 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 71 128 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 128 248 2 35 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 128 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 69
  128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 128 248 4 17 32 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 128 248 (accept_3_2 67
  128 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 128 248 2 33 64 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 128 248
  (Polychromatic418967fa.accept_18_11_2_14_1_3351 65 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 64 128 248 8 8 16 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 63 128 248 (Polychromatic418967fa.accept_19_6_14_1_1_2752 63 128 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 128 248 2 31 64 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 128 248 (accept_3_2 61 128 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 128 248 4 15 32 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 128 248
  (Polychromatic418967fa.accept_13_7_11_1_1_2903 59 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 128 248 2 29 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 128 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 57 128 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 128 248 8 7 16 31 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 128 248 (accept_3_2 55 128 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 128 248 2 27 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 128 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 53
  128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 128 248 4 13 32 62 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 128 248
  (Polychromatic418967fa.accept_9_6_2_5_1_506 51 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 128 248 2 25 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 128 248 (accept_3_2 49 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 128 248 8 6 16 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 128 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 47 128 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 128 248 2 23 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 128 248 (Polychromatic418967fa.accept_11_1_7_6_1_378
  45 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 128 248 4 11 32 62
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 128 248
  (accept_3_2 43 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 128 248 2 21 64 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 128 248
  (Polychromatic418967fa.accept_7_6_2_3_1_107 41 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 128 248 8 5 16 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 39 128 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 39 128 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 128 248 2 19 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 128 248 (accept_3_2 37 128 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 36 128 248 4 9 32 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 128 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 35 128 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 128 248 2 17 64 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 128 248
  (Polychromatic418967fa.accept_7_5_2_3_1_106 33 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 128 248 8 4 16 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 31 128 248 (accept_3_2 31 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30
  128 248 2 15 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 128 248 (Polychromatic418967fa.accept_7_1_2_3_1_257 29 128 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 128 248 4 7 32 62 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 128 248 (Polychromatic418967fa.accept_7_6_2_3_1_107 27
  128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 128 248 2 13 64 124 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 128 248 (accept_3_2 25
  128 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 128 248 8 3 16 31 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 128 248
  (Polychromatic418967fa.accept_11_1_7_6_1_378 23 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 128 248 2 11 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 128 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 21 128 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 128 248 4 5 32 62 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 128 248 (accept_3_2 19 128 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 128 248 2 9 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 128 248 (Polychromatic418967fa.accept_9_8_2_5_1_237 17
  128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 128 248 8 2 16 31 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 128 248
  (Polychromatic418967fa.accept_7_1_2_3_1_257 15 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 128 248 2 7 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 128 248 (accept_3_2 13 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 128 248 4 3 32 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 128 248 (Polychromatic418967fa.accept_18_11_2_14_1_3351 11 128 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 128 248 2 5 64 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 128 248
  (Polychromatic418967fa.accept_13_9_11_1_1_1375 9 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 128 248 8 1 16 31 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 128 248 (accept_3_2 7 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 128
  248 2 3 64 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  128 248 (Polychromatic418967fa.accept_7_5_2_3_1_106 5 128 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 128 248 4 1 32 62 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 3 128 248 (Polychromatic418967fa.accept_9_3_2_5_1_234 3 128 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 128 248 2 1 64 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 128 248 (accept_3_2 1 128 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 128
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 122 127 248 (Eq.refl Bool.true) (allA_of_3_0 122 127 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 123 126 248 (Eq.refl Bool.true) (allA_succ_of_gcd 122 126 248 2 61 63 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 121 126 248 (accept_3_2 121 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 120 126 248 2 60 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 119 126 248 (Polychromatic418967fa.accept_13_2_9_1_1_67
  119 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 118 126 248 2 59 63 124
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 117 126 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 117 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 116 126 248 2 58 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 115 126 248 (accept_3_2 115 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 126 248 2 57 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 126 248 (Polychromatic418967fa.accept_10_3_6_8_1_1169 113 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 126 248 2 56 63 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 111 126 248
  (Polychromatic418967fa.accept_11_1_5_6_1_397 111 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 110 126 248 2 55 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 109 126 248 (accept_3_2 109 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 126 248 2 54 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 126 248 (Polychromatic418967fa.accept_15_2_6_8_1_754 107 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 126 248 2 53 63 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 126 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 105 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 126 248 2 52 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 126 248 (accept_3_2 103 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 126 248 2 51 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 126 248 (Polychromatic418967fa.accept_13_10_9_1_1_5609 101 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 126 248 2 50 63 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 126 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 99 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 126 248 2 49 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 126 248 (accept_3_2 97 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 126 248 2 48 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 126 248 (Polychromatic418967fa.accept_25_20_1_23_1_15012 95 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 126 248 2 47 63 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 126 248
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 93 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 126 248 2 46 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 126 248 (accept_3_2 91 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 126 248 2 45 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 126 248 (Polychromatic418967fa.accept_11_1_5_6_1_397 89 126 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 126 248 2 44 63 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 126 248
  (Polychromatic418967fa.accept_11_10_5_6_1_1842 87 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 126 248 2 43 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 126 248 (accept_3_2 85 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 126 248 2 42 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 126 248 (Polychromatic418967fa.accept_10_3_6_8_1_1169 83 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 126 248 2 41 63 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 126 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 81 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 126 248 2 40 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 126 248 (accept_3_2 79 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 126 248 2 39 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 126 248 (Polychromatic418967fa.accept_15_2_6_8_1_754 77 126 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 126 248 2 38 63 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 126 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 75 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 126 248 2 37 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 126 248 (accept_3_2 73 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 126 248 2 36 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 126 248 (Polychromatic418967fa.accept_13_6_9_1_1_5604 71 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 126 248 2 35 63 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 126 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 69 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 126 248 2 34 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 126 248 (accept_3_2 67 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 126 248 2 33 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 126 248 (Polychromatic418967fa.accept_11_10_5_6_1_1842 65 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 126 248 2 32 63 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 126 248
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 63 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 126 248 2 31 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 126 248 (accept_3_2 61 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 126 248 2 30 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 126 248 (Polychromatic418967fa.accept_15_14_6_8_1_1410 59 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 126 248 2 29 63 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 126 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 57 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 126 248 2 28 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 126 248 (accept_3_2 55 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 126 248 2 27 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 126 248 (Polychromatic418967fa.accept_10_3_6_8_1_1169 53 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 126 248 2 26 63 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 126 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 51 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 126 248 2 25 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 126 248 (accept_3_2 49 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 126 248 2 24 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 126 248 (Polychromatic418967fa.accept_13_8_9_1_1_2147 47 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 126 248 2 23 63 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 126 248
  (Polychromatic418967fa.accept_11_1_5_6_1_397 45 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 126 248 2 22 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 126 248 (accept_3_2 43 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 126 248 2 21 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 126 248 (Polychromatic418967fa.accept_13_2_9_1_1_67 41 126 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 126 248 2 20 63 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 126 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 39 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 126 248 2 19 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 126 248 (accept_3_2 37 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 126 248 2 18 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 126 248 (Polychromatic418967fa.accept_17_1_7_10_1_1835 35 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 126 248 2 17 63 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 126 248
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 33 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 126 248 2 16 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 126 248 (accept_3_2 31 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 126 248 2 15 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 126 248 (Polychromatic418967fa.accept_15_14_6_8_1_1410 29 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 126 248 2 14 63 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 126 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 27 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 126 248 2 13 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 126 248 (accept_3_2 25 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 126 248 2 12 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 126 248 (Polychromatic418967fa.accept_10_3_6_8_1_1169 23 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 126 248 2 11 63 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 126 248
  (Polychromatic418967fa.accept_11_10_5_6_1_1842 21 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 126 248 2 10 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 126 248 (accept_3_2 19 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 126 248 2 9 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 126 248 (Polychromatic418967fa.accept_15_2_6_8_1_754 17 126 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 126 248 2 8 63 124 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 126 248
  (Polychromatic418967fa.accept_12_3_6_8_1_969 15 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 126 248 2 7 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 126 248 (accept_3_2 13 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 126 248 2 6 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 126 248 (Polychromatic418967fa.accept_13_11_9_1_1_1407 11 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 126 248 2 5 63 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 126 248
  (Polychromatic418967fa.accept_12_9_6_8_1_518 9 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 126 248 2 4 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 126 248 (accept_3_2 7 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 126
  248 2 3 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  126 248 (Polychromatic418967fa.accept_13_5_9_1_1_1405 5 126 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 126 248 2 2 63 124 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 126 248 (Polychromatic418967fa.accept_10_3_6_8_1_1169 3 126 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 126 248 2 1 63 124 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 126 248 (accept_3_2 1 126 248
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 126
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 124 125 248 (Eq.refl Bool.true) (allA_succ_of_accept 123 125 248
  (Polychromatic418967fa.accept_6_3_5_2_1_12 123 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 122 125 248 (Polychromatic418967fa.accept_10_2_5_8_1_139 122 125 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 125 248 (accept_3_2 121 125 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 120 125 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 120 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 125 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 119 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 125 248 (accept_3_2 118 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 117 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 125 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 116 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 125 248 (accept_3_2 115 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 125 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 114 125
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 125 248
  (Polychromatic418967fa.accept_10_3_5_8_1_1132 113 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 125 248 (accept_3_2 112 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 111 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 125 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 110 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 125 248 (accept_3_2 109 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 125 248 (Polychromatic418967fa.accept_15_3_5_8_1_1387 108 125
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 125 248
  (Polychromatic418967fa.accept_7_2_6_3_1_100 107 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 125 248 (accept_3_2 106 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 105 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 125 248 (Polychromatic418967fa.accept_15_14_5_8_1_3175 104 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 125 248 (accept_3_2 103 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 125 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 102 125
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 125 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 101 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 125 248 (accept_3_2 100 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 99 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 125 248 (Polychromatic418967fa.accept_12_2_5_8_1_159 98 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 125 248 (accept_3_2 97 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 125 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 96 125 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 125 248
  (Polychromatic418967fa.accept_7_4_6_3_1_271 95 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 125 248 (accept_3_2 94 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 93 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 125 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 92 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 125 248 (accept_3_2 91 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 125 248 (Polychromatic418967fa.accept_11_2_4_6_1_2412 90 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 125 248
  (Polychromatic418967fa.accept_13_11_8_1_1_3815 89 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 125 248 (accept_3_2 88 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 87 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 125 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 86 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 125 248 (accept_3_2 85 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 125 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 84 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 125 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 83 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 125 248 (accept_3_2 82 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 81 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 125 248 (Polychromatic418967fa.accept_17_12_6_10_1_7807 80 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 125 248 (accept_3_2 79 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 125 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 78 125 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 125 248
  (Polychromatic418967fa.accept_10_7_5_8_1_1167 77 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 125 248 (accept_3_2 76 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 75 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 125 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 74 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 125 248 (accept_3_2 73 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 125 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 72 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 125 248
  (Polychromatic418967fa.accept_13_6_8_1_1_2913 71 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 125 248 (accept_3_2 70 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 69 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 125 248 (Polychromatic418967fa.accept_11_2_4_6_1_2412 68 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 125 248 (accept_3_2 67 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 125 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 66 125 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 125 248
  (Polychromatic418967fa.accept_7_2_6_3_1_100 65 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 125 248 (accept_3_2 64 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 125 248 (Polychromatic418967fa.accept_10_2_5_8_1_139 62 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 125 248 (accept_3_2 61 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 125 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 60 125 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 125 248
  (Polychromatic418967fa.accept_13_7_8_1_1_2145 59 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 125 248 (accept_3_2 58 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 125 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 56 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 125 248 (accept_3_2 55 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 125 248 (Polychromatic418967fa.accept_20_14_5_8_1_4870 54 125 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 125 248
  (Polychromatic418967fa.accept_7_4_6_3_1_271 53 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 125 248 (accept_3_2 52 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 51 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 125 248 (Polychromatic418967fa.accept_12_2_5_8_1_159 50 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 125 248 (accept_3_2 49 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 125 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 48 125 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 125 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 47 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 125 248 (accept_3_2 46 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 125 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 44 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 125 248 (accept_3_2 43 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 125 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 42 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 125 248
  (Polychromatic418967fa.accept_15_11_5_8_1_3157 41 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 125 248 (accept_3_2 40 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 125 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 38 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 125 248 (accept_3_2 37 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 125 248 (Polychromatic418967fa.accept_16_4_13_8_1_3424 36 125 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 125 248
  (Polychromatic418967fa.accept_11_2_4_6_1_2412 35 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 125 248 (accept_3_2 34 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 125 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 32 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 125 248 (accept_3_2 31 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 125 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 30 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 125 248
  (Polychromatic418967fa.accept_9_2_8_5_1_228 29 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 125 248 (accept_3_2 28 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 125 248 (Polychromatic418967fa.accept_12_2_5_8_1_159 26 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 125 248 (accept_3_2 25 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 125 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 24 125 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 125 248
  (Polychromatic418967fa.accept_7_2_6_3_1_100 23 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 125 248 (accept_3_2 22 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 125 248 (Polychromatic418967fa.accept_9_2_8_5_1_228 20 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 125 248 (accept_3_2 19 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 125 248 (Polychromatic418967fa.accept_7_4_6_3_1_271 18 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 125 248
  (Polychromatic418967fa.accept_10_7_5_8_1_1167 17 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 125 248 (accept_3_2 16 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 125 248 (Polychromatic418967fa.accept_12_2_5_8_1_159 14 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 125 248 (accept_3_2 13 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 125 248 (Polychromatic418967fa.accept_9_3_8_5_1_65 12 125 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 125 248
  (Polychromatic418967fa.accept_7_4_6_3_1_271 11 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 125 248 (accept_3_2 10 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 125 248 (Polychromatic418967fa.accept_19_8_11_1_1_8320 8 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 125 248 (accept_3_2 7 125 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 125 248 (Polychromatic418967fa.accept_9_6_8_5_1_837 6 125 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 125 248
  (Polychromatic418967fa.accept_13_5_8_1_1_2161 5 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 125 248 (accept_3_2 4 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  125 248 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 125 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 125 248 (Polychromatic418967fa.accept_7_2_6_3_1_100 2 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 125 248 (accept_3_2 1 125 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 125
  248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 124 248 (allA_of_3_0 124 124 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 123 248
  (allA_succ_of_accept 122 123 248 (Polychromatic418967fa.accept_13_5_6_1_1_822 122 123 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 123 248 (accept_3_2 121 123 248 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 120 123 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 120 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 119 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 123 248 (accept_3_2 118 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 123 248 (Polychromatic418967fa.accept_15_12_3_8_1_5245 117 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 116 123 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 116 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 123 248 (accept_3_2 115 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 123 248 (Polychromatic418967fa.accept_11_4_2_6_1_389 114 123
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 113 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 123 248 (accept_3_2 112 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 123 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 111 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 123 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 110 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 123 248 (accept_3_2 109 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 123 248 (Polychromatic418967fa.accept_16_12_11_8_1_832 108
  123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 107 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 123 248 (accept_3_2 106 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 123 248 (Polychromatic418967fa.accept_10_5_3_8_1_1165 105 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 123 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 104 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 123 248 (accept_3_2 103 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 123 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 102 123
  248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 101 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 123 248 (accept_3_2 100 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 123 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 99 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 123 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 98 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 123 248 (accept_3_2 97 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 123 248 (Polychromatic418967fa.accept_10_6_3_8_1_1660 96 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 95 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 123 248 (accept_3_2 94 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 123 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 93 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 123 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 92 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 123 248 (accept_3_2 91 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 123 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 90 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 89 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 123 248 (accept_3_2 88 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 123 248 (Polychromatic418967fa.accept_13_9_6_1_1_2902 87 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 123 248 (Polychromatic418967fa.accept_10_6_3_8_1_1660 86 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 123 248 (accept_3_2 85 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 123 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 84 123 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 83 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 123 248 (accept_3_2 82 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 123 248 (Polychromatic418967fa.accept_10_1_3_8_1_136 81 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 123 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 80 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 123 248 (accept_3_2 79 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 123 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 78 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 77 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 123 248 (accept_3_2 76 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 123 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 75 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 123 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 74 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 123 248 (accept_3_2 73 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 123 248 (Polychromatic418967fa.accept_13_7_6_1_1_368 72 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 71 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 123 248 (accept_3_2 70 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 123 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 69 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 123 248 (Polychromatic418967fa.accept_13_3_6_1_1_3797 68 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 123 248 (accept_3_2 67 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 123 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 66 123 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 65 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 123 248 (accept_3_2 64 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 123 248 (Polychromatic418967fa.accept_14_7_11_10_1_2155 63 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 123 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 62 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 123 248 (accept_3_2 61 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 123 248 (Polychromatic418967fa.accept_13_8_6_1_1_3808 60 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 59 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 123 248 (accept_3_2 58 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 123 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 57 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 123 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 56 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 123 248 (accept_3_2 55 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 123 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 54 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 53 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 123 248 (accept_3_2 52 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 123 248 (Polychromatic418967fa.accept_10_1_3_8_1_136 51 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 123 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 50 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 123 248 (accept_3_2 49 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 123 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 48 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 47 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 123 248 (accept_3_2 46 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 123 248 (Polychromatic418967fa.accept_10_5_3_8_1_1165 45 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 123 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 44 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 123 248 (accept_3_2 43 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 123 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 42 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 41 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 123 248 (accept_3_2 40 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 123 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 39 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 123 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 38 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 123 248 (accept_3_2 37 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 123 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 36 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 35 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 123 248 (accept_3_2 34 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 123 248 (Polychromatic418967fa.accept_13_7_6_1_1_368 33 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 123 248 (Polychromatic418967fa.accept_17_15_4_10_1_3968 32 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 123 248 (accept_3_2 31 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 123 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 30 123 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 29 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 123 248 (accept_3_2 28 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 123 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 27 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 123 248 (Polychromatic418967fa.accept_9_8_6_5_1_513 26 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 123 248 (accept_3_2 25 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 123 248 (Polychromatic418967fa.accept_15_9_3_8_1_3155 24 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 23 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 123 248 (accept_3_2 22 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 123 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 21 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 123 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 20 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 123 248 (accept_3_2 19 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 123 248 (Polychromatic418967fa.accept_12_6_3_8_1_512 18 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 17 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 123 248 (accept_3_2 16 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 123 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 15 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 123 248 (Polychromatic418967fa.accept_19_14_9_1_1_8315 14 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 123 248 (accept_3_2 13 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 123 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 12 123 248
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 11 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 123 248 (accept_3_2 10 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  123 248 (Polychromatic418967fa.accept_13_9_6_1_1_2902 9 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 123 248 (Polychromatic418967fa.accept_7_1_4_3_1_21 8 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 123 248 (accept_3_2 7 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 123 248 (Polychromatic418967fa.accept_7_6_4_3_1_266 6 123 248 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 123 248
  (Polychromatic418967fa.accept_6_5_3_2_1_68 5 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 123 248 (accept_3_2 4 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  123 248 (Polychromatic418967fa.accept_9_3_6_5_1_63 3 123 248 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 123 248 (Polychromatic418967fa.accept_9_2_6_5_1_227 2 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 123 248 (accept_3_2 1 123 248 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 123
  248)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (Polychromatic418967fa.branch_248_segment_000))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


