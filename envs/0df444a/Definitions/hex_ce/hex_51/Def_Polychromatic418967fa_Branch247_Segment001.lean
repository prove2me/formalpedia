-- Prove2me | Definitions.hex_ce.hex_51.Def_Polychromatic418967fa_Branch247_Segment001
-- name    : Polychromatic418967fa_Branch247_Segment001
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:44:00.604921+00:00
-- url     : https://prove2.me/theorems/ce51775b-1863-4ca2-b606-5311801d9c9a
-- title:
--   Polychromatic branch proof segment
-- statement:
--   Checked segment of the pinned Polychromatic branch proof. Kernel types, definition values and allowed axioms match the original proof.
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/FourThree/Compute.lean

import Definitions.hex_c1.hex_a3.Def_Polychromatic418967fa_Helpers016
import Definitions.hex_09.hex_f0.Def_Polychromatic418967fa_Branch247_Segment000
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.defProp false

def Polychromatic418967fa.branch_247_segment_001 : allB 216 247 :=
  allB_succ' 33 215 247 (Eq.refl Bool.true) (allA_of_3_1 33 215 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ'
  34 214 247 (Eq.refl Bool.true) (allA_succ_of_accept 33 214 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 214 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 214 247 (accept_3_3 32 214 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 214 247 (Polychromatic418967fa.accept_10_1_4_7_1_374
  31 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 214 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 30 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 214 247 (accept_3_3 29 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 214 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 28 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 214 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 27 214 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 214 247 (accept_3_3 26 214 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 214 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 214 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 214 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 24 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 214 247 (accept_3_3 23 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 214 247 (Polychromatic418967fa.accept_10_2_4_7_1_352 22 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 214 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 214 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 214 247 (accept_3_3 20 214 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 214 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 19 214 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 214 247
  (Polychromatic418967fa.accept_15_3_4_7_1_1352 18 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 214 247 (accept_3_3 17 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 214 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 16 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 214 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 15 214 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 214 247 (accept_3_3 14 214 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 214 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 214 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 214 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 12 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 214 247 (accept_3_3 11 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 214 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 10 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 214 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 214 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 214 247 (accept_3_3 8 214 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 214 247 (Polychromatic418967fa.accept_21_7_4_16_1_5888 7 214 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 214 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 6 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 214 247 (accept_3_3 5 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  214 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 4 214 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 214 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 3 214 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 214 247 (accept_3_3 2 214 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 214 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 214 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 214 247)))))))))))))))))))))))))))))))))) (allB_succ' 35
  213 247 (Eq.refl Bool.true) (allA_succ_of_accept 34 213 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 213 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 213 247
  (Polychromatic418967fa.accept_7_5_3_2_1_249 33 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 213 247 (accept_3_3 32 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 213 247 (Polychromatic418967fa.accept_21_10_3_16_1_5909 31 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 213 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 213 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 213 247 (accept_3_3 29 213 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 213 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 213 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 213 247
  (Polychromatic418967fa.accept_7_6_3_2_1_461 27 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 213 247 (accept_3_3 26 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 213 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 25 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 213 247 (Polychromatic418967fa.accept_10_4_3_7_1_1110 24 213 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 213 247 (accept_3_3 23 213 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 213 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 213 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 213 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 21 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 213 247 (accept_3_3 20 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 213 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 19 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 213 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 213 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 213 247 (accept_3_3 17 213 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 213 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 213 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 213 247
  (Polychromatic418967fa.accept_7_1_3_2_1_13 15 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 213 247 (accept_3_3 14 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 213 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 13 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 213 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 12 213 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 213 247 (accept_3_3 11 213 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 213 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 213 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 213 247
  (Polychromatic418967fa.accept_21_9_3_16_1_1684 9 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 213 247 (accept_3_3 8 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  213 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 7 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 213 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 213 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 213 247 (accept_3_3 5 213 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 213 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 213 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 213 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 3 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 213 247 (accept_3_3 2 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  213 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 1 213 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 213 247))))))))))))))))))))))))))))))))))) (allB_succ' 36 212 247 (Eq.refl Bool.true)
  (allA_of_3_1 36 212 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 37 211 247 (Eq.refl Bool.true)
  (allA_succ_of_accept 36 211 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 36 211 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 211 247 (accept_3_3 35 211 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 211 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 34 211 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 211 247
  (Polychromatic418967fa.accept_22_11_13_5_1_7084 33 211 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 211 247 (accept_3_3 32 211 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 211 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 31 211 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 211 247 (Polychromatic418967fa.accept_11_8_2_5_1_1769 30 211
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 211 247 (accept_3_3 29 211
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 211 247
  (Polychromatic418967fa.accept_8_4_3_7_1_491 28 211 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 211 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 27 211 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 211 247 (accept_3_3 26 211 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 211 247 (Polychromatic418967fa.accept_15_10_1_7_1_5207 25 211 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 211 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 24 211 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 211 247 (accept_3_3 23 211 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 211 247 (Polychromatic418967fa.accept_14_8_1_9_1_2085 22 211 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 211 247 (Polychromatic418967fa.accept_15_6_1_7_1_4079 21 211 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 211 247 (accept_3_3 20 211 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 211 247 (Polychromatic418967fa.accept_11_8_2_5_1_1769 19 211
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 211 247
  (Polychromatic418967fa.accept_20_18_11_7_1_6344 18 211 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 211 247 (accept_3_3 17 211 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 211 247 (Polychromatic418967fa.accept_10_6_1_7_1_342 16 211 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 211 247 (Polychromatic418967fa.accept_16_15_3_7_1_3389 15 211
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 211 247 (accept_3_3 14 211
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 211 247
  (Polychromatic418967fa.accept_7_6_1_2_1_230 13 211 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 211 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 12 211 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 211 247 (accept_3_3 11 211 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 211 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 10 211 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 211 247 (Polychromatic418967fa.accept_15_9_1_7_1_1350
  9 211 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 211 247 (accept_3_3 8
  211 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 211 247
  (Polychromatic418967fa.accept_21_7_1_16_1_9032 7 211 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 211 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 6 211 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 211 247 (accept_3_3 5 211 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 211 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 4 211 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 211 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 3
  211 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 211 247 (accept_3_3 2 211
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 211 247
  (Polychromatic418967fa.accept_20_1_11_7_1_10755 1 211 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 211 247))))))))))))))))))))))))))))))))))))) (allB_succ' 38 210 247 (Eq.refl Bool.true) (allA_succ_of_accept
  37 210 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 210 247 (Polychromatic418967fa.accept_23_13_3_17_1_14989 36 210 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 210 247 (accept_3_3 35 210 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 210 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 34 210 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 210 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 33 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 210 247 (accept_3_3 32 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 210 247 (Polychromatic418967fa.accept_20_11_10_7_1_9280 31 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 210 247 (Polychromatic418967fa.accept_24_6_18_7_1_4498 30 210 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 210 247 (accept_3_3 29 210 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 210 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 28 210 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 210 247
  (Polychromatic418967fa.accept_16_11_2_7_1_3374 27 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 210 247 (accept_3_3 26 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 210 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 210 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 24 210 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 210 247 (accept_3_3 23 210 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 210 247 (Polychromatic418967fa.accept_27_22_21_4_1_11191 22 210 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 210 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 210 247 (accept_3_3 20 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 210 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 19 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 210 247 (Polychromatic418967fa.accept_20_18_10_7_1_9245 18 210 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 210 247 (accept_3_3 17 210 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 210 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 16 210 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 210 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 15 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 210 247 (accept_3_3 14 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 210 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 210 247 (Polychromatic418967fa.accept_16_12_2_7_1_6853 12 210 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 210 247 (accept_3_3 11 210 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 210 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 10 210 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 210 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 210 247 (accept_3_3 8 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  210 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 7 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 210 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 6 210 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 210 247 (accept_3_3 5 210 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 210 247 (Polychromatic418967fa.accept_22_4_12_5_1_11851 4 210 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 210 247
  (Polychromatic418967fa.accept_17_3_6_9_1_2761 3 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 210 247 (accept_3_3 2 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  210 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 210 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 210 247)))))))))))))))))))))))))))))))))))))) (allB_succ' 39 209 247 (Eq.refl Bool.true)
  (allA_of_3_1 39 209 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 40 208 247 (Eq.refl Bool.true)
  (allA_succ_of_gcd 39 208 247 13 3 16 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 208 247 (accept_3_3 38 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 208 247 (Polychromatic418967fa.accept_11_4_10_5_1_1202 37 208 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 208 247 (Polychromatic418967fa.accept_15_6_13_7_1_222 36 208
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 208 247 (accept_3_3 35 208
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 208 247
  (Polychromatic418967fa.accept_9_7_1_4_1_217 34 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 208 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 33 208 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 208 247 (accept_3_3 32 208 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 208 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 31 208 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 208 247 (Polychromatic418967fa.accept_9_3_1_4_1_216
  30 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 208 247 (accept_3_3 29
  208 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 208 247
  (Polychromatic418967fa.accept_11_6_10_5_1_341 28 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 208 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 27 208 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 208 247 13 2 16 19 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 208 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 25
  208 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 208 247
  (Polychromatic418967fa.accept_7_3_5_2_1_17 24 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 208 247 (accept_3_3 23 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 208 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 22 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 208 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 21 208 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 208 247 (accept_3_3 20 208 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 208 247 (Polychromatic418967fa.accept_10_9_8_7_1_714 19 208 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 208 247
  (Polychromatic418967fa.accept_7_4_5_2_1_243 18 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 208 247 (accept_3_3 17 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 208 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 16 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 208 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 15 208 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 208 247 (accept_3_3 14 208 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 13 208 247 13 1 16 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 12 208 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 12 208 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 208 247 (accept_3_3 11 208 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 208 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 10
  208 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 208 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 208 247 (accept_3_3 8 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  208 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 7 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 208 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 6 208 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 208 247 (accept_3_3 5 208 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 208 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 4 208 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 208 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 208 247 (accept_3_3 2 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  208 247 (Polychromatic418967fa.accept_18_1_10_13_1_500 1 208 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 208 247)))))))))))))))))))))))))))))))))))))))) (allB_succ' 41 207 247 (Eq.refl Bool.true)
  (allA_succ_of_accept 40 207 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 207 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 207 247 (Polychromatic418967fa.accept_18_3_9_13_1_1235 39 207
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 207 247 (accept_3_3 38 207
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 207 247
  (Polychromatic418967fa.accept_22_15_9_5_1_14988 37 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 207 247 (Polychromatic418967fa.accept_15_6_12_7_1_1360 36 207 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 207 247 (accept_3_3 35 207 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 207 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 207 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 207 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 33 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 207 247 (accept_3_3 32 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 207 247 (Polychromatic418967fa.accept_25_6_7_22_1_14987 31 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 207 247 (Polychromatic418967fa.accept_14_2_11_9_1_2925 30 207 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 207 247 (accept_3_3 29 207 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 207 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 207 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 207 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 27 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 207 247 (accept_3_3 26 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 207 247 (Polychromatic418967fa.accept_15_10_12_7_1_1358 25 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 207 247 (Polychromatic418967fa.accept_16_8_15_7_1_5658 24 207 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 207 247 (accept_3_3 23 207 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 207 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 207 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 207 247
  (Polychromatic418967fa.accept_12_9_3_7_1_924 21 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 207 247 (accept_3_3 20 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 207 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 19 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 207 247 (Polychromatic418967fa.accept_11_7_9_5_1_338 18 207 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 207 247 (accept_3_3 17 207 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 207 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 207 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 207 247
  (Polychromatic418967fa.accept_21_15_18_16_1_2942 15 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 207 247 (accept_3_3 14 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 207 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 13 207 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 207 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 12 207 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 207 247 (accept_3_3 11 207 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 207 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 10
  207 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 207 247
  (Polychromatic418967fa.accept_12_9_3_7_1_924 9 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 207 247 (accept_3_3 8 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  207 247 (Polychromatic418967fa.accept_11_7_9_5_1_338 7 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 207 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 6 207 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 207 247 (accept_3_3 5 207 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 207 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 207 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 207 247
  (Polychromatic418967fa.accept_15_3_12_7_1_1346 3 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 207 247 (accept_3_3 2 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  207 247 (Polychromatic418967fa.accept_17_1_3_9_1_958 1 207 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 207 247))))))))))))))))))))))))))))))))))))))))) (allB_succ' 42 206 247 (Eq.refl Bool.true)
  (allA_of_3_1 42 206 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 43 205 247 (Eq.refl Bool.true)
  (allA_succ_of_accept 42 205 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 205 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 205 247 (accept_3_3 41 205 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 205 247 (Polychromatic418967fa.accept_18_4_7_13_1_3303 40 205 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 205 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 39 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 205 247 (accept_3_3 38 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 205 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 37 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 205 247 (Polychromatic418967fa.accept_16_4_13_7_1_4522 36 205 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 205 247 (accept_3_3 35 205 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 205 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 205 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 205 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 33 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 205 247 (accept_3_3 32 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 205 247 (Polychromatic418967fa.accept_11_9_7_5_1_749 31 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 205 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 205 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 205 247 (accept_3_3 29 205 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 205 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 28 205 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 205 247
  (Polychromatic418967fa.accept_15_12_10_7_1_1357 27 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 205 247 (accept_3_3 26 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 205 247 (Polychromatic418967fa.accept_16_9_13_7_1_1509 25 205 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 205 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 24 205 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 205 247 (accept_3_3 23 205 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 205 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 22
  205 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 205 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 21 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 205 247 (accept_3_3 20 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 205 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 19 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 205 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 205 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 205 247 (accept_3_3 17 205 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 205 247 (Polychromatic418967fa.accept_15_1_10_7_1_4087 16 205 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 205 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 15 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 205 247 (accept_3_3 14 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 205 247 (Polychromatic418967fa.accept_10_3_5_7_1_330 13 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 205 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 12 205 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 205 247 (accept_3_3 11 205 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 205 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 205 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 205 247
  (Polychromatic418967fa.accept_11_9_7_5_1_749 9 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 205 247 (accept_3_3 8 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  205 247 (Polychromatic418967fa.accept_29_7_2_15_1_14986 7 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 205 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 205 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 205 247 (accept_3_3 5 205 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 205 247 (Polychromatic418967fa.accept_15_4_10_7_1_1356 4 205 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 205 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 3 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 205 247 (accept_3_3 2 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  205 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 1 205 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 205 247))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 44 204 247 (Eq.refl Bool.true)
  (allA_succ_of_accept 43 204 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 43 204 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 204 247 (Polychromatic418967fa.accept_10_2_4_7_1_352 42 204
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 204 247 (accept_3_3 41 204
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 204 247
  (Polychromatic418967fa.accept_16_8_12_7_1_2399 40 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 204 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 39 204 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 204 247 (accept_3_3 38 204 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 204 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 37 204 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 204 247
  (Polychromatic418967fa.accept_16_4_12_7_1_4475 36 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 204 247 (accept_3_3 35 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 204 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 34 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 204 247 (Polychromatic418967fa.accept_10_3_4_7_1_353 33 204 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 204 247 (accept_3_3 32 204 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 204 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 31 204 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 204 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 30 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 204 247 (accept_3_3 29 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 204 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 28 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 204 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 27 204 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 204 247 (accept_3_3 26 204 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 204 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 25 204 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 204 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 24 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 204 247 (accept_3_3 23 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 204 247 (Polychromatic418967fa.accept_10_2_4_7_1_352 22 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 204 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 21 204 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 204 247 (accept_3_3 20 204 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 204 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 19 204 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 204 247
  (Polychromatic418967fa.accept_16_2_12_7_1_3410 18 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 204 247 (accept_3_3 17 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 204 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 16 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 204 247 (Polychromatic418967fa.accept_14_1_8_9_1_1312 15 204 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 204 247 (accept_3_3 14 204 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 204 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 13 204 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 204 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 12 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 204 247 (accept_3_3 11 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 204 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 10 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 204 247 (Polychromatic418967fa.accept_18_9_6_13_1_4499 9 204 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 204 247 (accept_3_3 8 204 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 204 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 7 204 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 204 247
  (Polychromatic418967fa.accept_7_6_1_2_1_230 6 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 204 247 (accept_3_3 5 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  204 247 (Polychromatic418967fa.accept_16_4_12_7_1_4475 4 204 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 204 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 3 204 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 204 247 (accept_3_3 2 204 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 204 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 1 204 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 204 247))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 45 203 247 (Eq.refl Bool.true) (allA_of_3_1 45 203 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 46 202 247 (Eq.refl Bool.true) (allA_succ_of_accept 45 202 247 (Polychromatic418967fa.accept_4_1_2_3_1_9
  45 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 202 247 (accept_3_3 44
  202 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 202 247
  (Polychromatic418967fa.accept_7_1_6_2_1_18 43 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 202 247 (Polychromatic418967fa.accept_23_19_18_17_1_5027 42 202 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 202 247 (accept_3_3 41 202 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 202 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 40 202 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 202 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 202 247 (accept_3_3 38 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 202 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 202 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 36 202 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 202 247 (accept_3_3 35 202 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 202 247 (Polychromatic418967fa.accept_10_4_2_7_1_373 34 202 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 202 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 33 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 202 247 (accept_3_3 32 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 202 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 31 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 202 247 (Polychromatic418967fa.accept_16_14_10_7_1_2363 30 202 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 202 247 (accept_3_3 29 202 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 202 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 28 202
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 202 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 202 247 (accept_3_3 26 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 202 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 202 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 24 202 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 202 247 (accept_3_3 23 202 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 202 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 22 202 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 202 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 202 247 (accept_3_3 20 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 202 247 (Polychromatic418967fa.accept_10_9_2_7_1_1096 19 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 202 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 18 202 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 202 247 (accept_3_3 17 202 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 202 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 16 202 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 202 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 202 247 (accept_3_3 14 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 202 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 202 247 (Polychromatic418967fa.accept_20_12_2_7_1_4788 12 202 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 202 247 (accept_3_3 11 202 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 202 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 10 202 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 202 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 202 247 (accept_3_3 8 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  202 247 (Polychromatic418967fa.accept_17_7_15_9_1_9019 7 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 202 247 (Polychromatic418967fa.accept_17_6_15_9_1_1791 6 202 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 202 247 (accept_3_3 5 202 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 202 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 4 202 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 202 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 202 247 (accept_3_3 2 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  202 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 202 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 202 247)))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 47 201 247 (Eq.refl Bool.true)
  (allA_succ_of_accept 46 201 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 201 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 201 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 45 201 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 201 247 (accept_3_3 44 201 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 201 247 (Polychromatic418967fa.accept_9_7_3_4_1_218
  43 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 201 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 42 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 201 247 (accept_3_3 41 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 201 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 201 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 39 201 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 201 247 (accept_3_3 38 201 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 201 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 37 201 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 201 247
  (Polychromatic418967fa.accept_10_6_1_7_1_342 36 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 201 247 (accept_3_3 35 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 201 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 201 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 33 201 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 201 247 (accept_3_3 32 201 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 201 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 31 201 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 201 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 30 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 201 247 (accept_3_3 29 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 201 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 201 247 (Polychromatic418967fa.accept_12_3_9_7_1_472 27 201 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 201 247 (accept_3_3 26 201 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 201 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 25 201 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 201 247
  (Polychromatic418967fa.accept_7_3_5_2_1_17 24 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 201 247 (accept_3_3 23 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 201 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 201 247 (Polychromatic418967fa.accept_14_7_5_9_1_2911 21 201 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 201 247 (accept_3_3 20 201 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 201 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 19 201 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 201 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 18 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 201 247 (accept_3_3 17 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 201 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 201 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 15 201 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 201 247 (accept_3_3 14 201 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 201 247 (Polychromatic418967fa.accept_15_13_6_7_1_1369 13 201 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 201 247
  (Polychromatic418967fa.accept_15_12_6_7_1_1353 12 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 201 247 (accept_3_3 11 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 201 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 201 247 (Polychromatic418967fa.accept_18_9_3_13_1_5905 9 201 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 201 247 (accept_3_3 8 201 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 201 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 7 201 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 201 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 201 247 (accept_3_3 5 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  201 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 201 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 201 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 3 201 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 201 247 (accept_3_3 2 201 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 201 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 1 201 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 201 247)))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 48 200 247 (Eq.refl Bool.true) (allA_of_3_1 48 200 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 49 199 247 (Eq.refl Bool.true) (allA_succ_of_accept 48 199 247 (Polychromatic418967fa.accept_7_6_3_2_1_461
  48 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 199 247 (accept_3_3 47
  199 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 199 247
  (Polychromatic418967fa.accept_18_10_1_13_1_2192 46 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 199 247 (Polychromatic418967fa.accept_21_3_10_16_1_4340 45 199 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 199 247 (accept_3_3 44 199 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 199 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 43 199 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 199 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 42 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 199 247 (accept_3_3 41 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 199 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 40 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 199 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 39 199 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 199 247 (accept_3_3 38 199 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 199 247 (Polychromatic418967fa.accept_20_17_19_7_1_4767 37 199 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 199 247
  (Polychromatic418967fa.accept_7_1_3_2_1_13 36 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 199 247 (accept_3_3 35 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 199 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 34 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 199 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 33 199 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 199 247 (accept_3_3 32 199 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 199 247 (Polychromatic418967fa.accept_17_14_12_9_1_2774 31 199 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 199 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 30 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 199 247 (accept_3_3 29 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 199 247 (Polychromatic418967fa.accept_10_8_9_7_1_1118 28 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 199 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 27 199 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 199 247 (accept_3_3 26 199 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 199 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 25 199 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 199 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 24 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 199 247 (accept_3_3 23 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 199 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 22 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 199 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 21 199 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 199 247 (accept_3_3 20 199 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 199 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 19 199 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 199 247
  (Polychromatic418967fa.accept_10_8_9_7_1_1118 18 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 199 247 (accept_3_3 17 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 199 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 16 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 199 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 15 199 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 199 247 (accept_3_3 14 199 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 199 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 13 199 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 199 247
  (Polychromatic418967fa.accept_7_5_3_2_1_249 12 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 199 247 (accept_3_3 11 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 199 247 (Polychromatic418967fa.accept_15_10_4_7_1_3127 10 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 199 247 (Polychromatic418967fa.accept_21_9_10_16_1_7327 9 199 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 199 247 (accept_3_3 8 199 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 199 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 7 199 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 199 247
  (Polychromatic418967fa.accept_7_6_3_2_1_461 6 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 199 247 (accept_3_3 5 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  199 247 (Polychromatic418967fa.accept_17_4_12_9_1_6379 4 199 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 199 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 3 199 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 199 247 (accept_3_3 2 199 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 199 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 1 199 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 199 247)))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 50 198 247 (Eq.refl Bool.true) (allA_succ_of_accept 49 198 247 (Polychromatic418967fa.accept_4_1_2_3_1_9
  49 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 198 247
  (Polychromatic418967fa.accept_21_6_9_16_1_2939 48 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 198 247 (accept_3_3 47 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 198 247 (Polychromatic418967fa.accept_14_4_2_9_1_2092 46 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 198 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 198 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 198 247 (accept_3_3 44 198 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 198 247 (Polychromatic418967fa.accept_23_20_14_17_1_14985 43 198 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 198 247
  (Polychromatic418967fa.accept_15_12_3_7_1_4123 42 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 198 247 (accept_3_3 41 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 198 247 (Polychromatic418967fa.accept_15_10_3_7_1_715 40 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 198 247 (Polychromatic418967fa.accept_10_9_8_7_1_714 39 198 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 198 247 (accept_3_3 38 198 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 198 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 198 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 198 247
  (Polychromatic418967fa.accept_17_2_11_9_1_1739 36 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 198 247 (accept_3_3 35 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 198 247 (Polychromatic418967fa.accept_15_4_3_7_1_713 34 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 198 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 198 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 198 247 (accept_3_3 32 198 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 198 247 (Polychromatic418967fa.accept_16_15_6_7_1_4512 31 198 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 198 247
  (Polychromatic418967fa.accept_20_10_18_7_1_13529 30 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 198 247 (accept_3_3 29 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 198 247 (Polychromatic418967fa.accept_21_7_9_16_1_9027 28 198 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 198 247 (Polychromatic418967fa.accept_15_12_3_7_1_4123 27 198
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 198 247 (accept_3_3 26 198
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 198 247 (Polychromatic418967fa.accept_4_1_2_3_1_9
  25 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 198 247
  (Polychromatic418967fa.accept_21_3_9_16_1_10597 24 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 198 247 (accept_3_3 23 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 198 247 (Polychromatic418967fa.accept_20_2_18_7_1_3394 22 198 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 198 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 198 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 198 247 (accept_3_3 20 198 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 198 247 (Polychromatic418967fa.accept_10_9_8_7_1_714
  19 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 198 247
  (Polychromatic418967fa.accept_14_4_2_9_1_2092 18 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 198 247 (accept_3_3 17 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 198 247 (Polychromatic418967fa.accept_25_16_23_22_1_14984 16 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 198 247 (Polychromatic418967fa.accept_10_5_8_7_1_2174 15 198 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 198 247 (accept_3_3 14 198 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 198 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 198 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 198 247
  (Polychromatic418967fa.accept_15_12_3_7_1_4123 12 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 198 247 (accept_3_3 11 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 198 247 (Polychromatic418967fa.accept_15_10_3_7_1_715 10 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 198 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 198 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 198 247 (accept_3_3 8 198 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 198 247 (Polychromatic418967fa.accept_14_7_2_9_1_2093 7 198 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 198 247
  (Polychromatic418967fa.accept_21_6_9_16_1_2939 6 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 198 247 (accept_3_3 5 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  198 247 (Polychromatic418967fa.accept_14_4_2_9_1_2092 4 198 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 198 247 (Polychromatic418967fa.accept_17_3_11_9_1_5100 3 198 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 198 247 (accept_3_3 2 198 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 198 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 198 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 198
  247)))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 51 197 247 (Eq.refl Bool.true) (allA_of_3_1 51 197
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 52 196 247 (Eq.refl Bool.true) (allA_succ_of_accept 51 196
  247 (Polychromatic418967fa.accept_6_3_4_1_1_8 51 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 196 247 (accept_3_3 50 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 196 247 (Polychromatic418967fa.accept_20_9_16_7_1_1129 49 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 196 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 48 196 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 196 247 (accept_3_3 47 196 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 196 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 46 196 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 196 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 196 247 (accept_3_3 44 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 196 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 43 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 196 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 42 196 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 196 247 (accept_3_3 41 196 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 196 247 (Polychromatic418967fa.accept_11_7_9_5_1_338 40 196 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 196 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 196 247 (accept_3_3 38 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 196 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 37 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 196 247 (Polychromatic418967fa.accept_15_6_1_7_1_4079 36 196 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 196 247 (accept_3_3 35 196 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 196 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 34 196
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 196 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 196 247 (accept_3_3 32 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 196 247 (Polychromatic418967fa.accept_10_1_6_7_1_710 31 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 196 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 30 196 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 196 247 (accept_3_3 29 196 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 196 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 28 196 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 196 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 196 247 (accept_3_3 26 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 196 247 (Polychromatic418967fa.accept_15_10_1_7_1_5207 25 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 196 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 24 196 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 196 247 (accept_3_3 23 196 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 196 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 22 196 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 196 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 196 247 (accept_3_3 20 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 196 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 19 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 196 247 (Polychromatic418967fa.accept_11_7_9_5_1_338 18 196 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 196 247 (accept_3_3 17 196 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 196 247 (Polychromatic418967fa.accept_22_16_20_5_1_14983 16
  196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 196 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 196 247 (accept_3_3 14 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 196 247 (Polychromatic418967fa.accept_10_3_6_7_1_2188 13 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 196 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 12 196 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 196 247 (accept_3_3 11 196 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 196 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 10 196 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 196 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 196 247 (accept_3_3 8 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  196 247 (Polychromatic418967fa.accept_11_7_9_5_1_338 7 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 196 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 6 196 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 196 247 (accept_3_3 5 196 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 196 247 (Polychromatic418967fa.accept_21_4_7_16_1_2938 4 196 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 196 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 196 247 (accept_3_3 2 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  196 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 1 196 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 196 247)))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 53 195 247 (Eq.refl
  Bool.true) (allA_succ_of_gcd 52 195 247 13 4 15 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 51 195 247 (Polychromatic418967fa.accept_21_9_6_16_1_5857 51 195 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 195 247 (accept_3_3 50 195 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 195 247 (Polychromatic418967fa.accept_21_7_6_16_1_5834 49 195
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 195 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 48 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 195 247 (accept_3_3 47 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 195 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 195 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 45 195 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 195 247 (accept_3_3 44 195 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 195 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 43 195 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 195 247
  (Polychromatic418967fa.accept_10_2_5_7_1_1124 42 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 195 247 (accept_3_3 41 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 195 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 39 195 247 13 3 15 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 38 195 247 (accept_3_3 38 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 195 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 37 195 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 195 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 36 195 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 195 247 (accept_3_3 35 195 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 195 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 34
  195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 195 247
  (Polychromatic418967fa.accept_10_3_5_7_1_330 33 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 195 247 (accept_3_3 32 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 195 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 31 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 195 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 30 195 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 195 247 (accept_3_3 29 195 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 195 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 195 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 195 247
  (Polychromatic418967fa.accept_16_11_3_7_1_2375 27 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 195 247 13 2 15 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 195 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 25 195 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 195 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 24
  195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 195 247 (accept_3_3 23
  195 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 195 247
  (Polychromatic418967fa.accept_6_4_3_1_1_57 22 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 195 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 21 195 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 195 247 (accept_3_3 20 195 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 195 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 19 195 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 195 247 (Polychromatic418967fa.accept_7_4_6_2_1_451
  18 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 195 247 (accept_3_3 17
  195 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 195 247
  (Polychromatic418967fa.accept_6_4_3_1_1_57 16 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 195 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 15 195 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 195 247 (accept_3_3 14 195 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 13 195 247 13 1 15 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 12 195 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 12 195 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 195 247 (accept_3_3 11 195 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 195 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 195 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 195 247
  (Polychromatic418967fa.accept_12_9_3_7_1_924 9 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 195 247 (accept_3_3 8 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  195 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 7 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 195 247 (Polychromatic418967fa.accept_17_6_8_9_1_1771 6 195 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 195 247 (accept_3_3 5 195 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 195 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 195 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 195 247
  (Polychromatic418967fa.accept_7_3_6_2_1_90 3 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 195 247 (accept_3_3 2 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  195 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 1 195 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 195 247))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 54 194 247 (Eq.refl
  Bool.true) (allA_of_3_1 54 194 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 55 193 247 (Eq.refl Bool.true)
  (allA_succ_of_accept 54 193 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 193 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 193 247 (accept_3_3 53 193 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 193 247 (Polychromatic418967fa.accept_21_10_4_16_1_9079 52 193 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 193 247
  (Polychromatic418967fa.accept_15_6_13_7_1_222 51 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 193 247 (accept_3_3 50 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 193 247 (Polychromatic418967fa.accept_17_15_6_9_1_13743 49 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 193 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 48 193 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 193 247 (accept_3_3 47 193 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 193 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 193 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 193 247
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 45 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 193 247 (accept_3_3 44 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 193 247 (Polychromatic418967fa.accept_11_10_6_5_1_1239 43 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 193 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 193 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 193 247 (accept_3_3 41 193 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 193 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 40 193 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 193 247
  (Polychromatic418967fa.accept_15_9_13_7_1_1361 39 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 193 247 (accept_3_3 38 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 193 247 (Polychromatic418967fa.accept_17_3_6_9_1_2761 37 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 193 247 (Polychromatic418967fa.accept_10_6_3_7_1_2197 36 193 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 193 247 (accept_3_3 35 193 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 193 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 193 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 193 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 33 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 193 247 (accept_3_3 32 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 193 247 (Polychromatic418967fa.accept_21_10_4_16_1_9079 31 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 193 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 193 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 193 247 (accept_3_3 29 193 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 193 247 (Polychromatic418967fa.accept_21_7_4_16_1_5888 28 193 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 193 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 27 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 193 247 (accept_3_3 26 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 193 247 (Polychromatic418967fa.accept_10_5_3_7_1_1108 25 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 193 247 (Polychromatic418967fa.accept_10_4_3_7_1_1110 24 193 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 193 247 (accept_3_3 23 193 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 193 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 193 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 193 247
  (Polychromatic418967fa.accept_11_10_6_5_1_1239 21 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 193 247 (accept_3_3 20 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 193 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 19 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 193 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 193 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 193 247 (accept_3_3 17 193 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 193 247 (Polychromatic418967fa.accept_10_6_3_7_1_2197 16 193 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 193 247
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 15 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 193 247 (accept_3_3 14 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 193 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 13 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 193 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 12 193 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 193 247 (accept_3_3 11 193 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 193 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 193 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 193 247
  (Polychromatic418967fa.accept_15_9_13_7_1_1361 9 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 193 247 (accept_3_3 8 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  193 247 (Polychromatic418967fa.accept_21_7_4_16_1_5888 7 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 193 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 193 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 193 247 (accept_3_3 5 193 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 193 247 (Polychromatic418967fa.accept_10_4_3_7_1_1110 4 193 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 193 247
  (Polychromatic418967fa.accept_17_3_6_9_1_2761 3 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 193 247 (accept_3_3 2 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  193 247 (Polychromatic418967fa.accept_11_1_6_5_1_1732 1 193 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 193 247))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 56 192 247 (Eq.refl
  Bool.true) (allA_succ_of_accept 55 192 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 55 192 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 192 247 (Polychromatic418967fa.accept_7_5_3_2_1_249
  54 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 192 247 (accept_3_3 53
  192 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 192 247
  (Polychromatic418967fa.accept_9_7_3_4_1_218 52 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 192 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 51 192 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 192 247 (accept_3_3 50 192 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 192 247 (Polychromatic418967fa.accept_10_9_2_7_1_1096 49 192 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 192 247
  (Polychromatic418967fa.accept_7_6_3_2_1_461 48 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 192 247 (accept_3_3 47 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 192 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 46 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 192 247 (Polychromatic418967fa.accept_10_5_2_7_1_345 45 192 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 192 247 (accept_3_3 44 192 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 192 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 43 192 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 192 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 42 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 192 247 (accept_3_3 41 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 192 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 40 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 192 247 (Polychromatic418967fa.accept_10_9_2_7_1_1096 39 192 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 192 247 (accept_3_3 38 192 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 192 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 37 192 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 192 247
  (Polychromatic418967fa.accept_7_1_3_2_1_13 36 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 192 247 (accept_3_3 35 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 192 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 34 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 192 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 33 192 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 192 247 (accept_3_3 32 192 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 192 247 (Polychromatic418967fa.accept_17_14_5_9_1_7766 31 192 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 192 247
  (Polychromatic418967fa.accept_17_13_5_9_1_1762 30 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 192 247 (accept_3_3 29 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 192 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 28 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 192 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 27 192 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 192 247 (accept_3_3 26 192 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 192 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 25 192 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 192 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 24 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 192 247 (accept_3_3 23 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 192 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 22 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 192 247 (Polychromatic418967fa.accept_15_6_12_7_1_1360 21 192 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 192 247 (accept_3_3 20 192 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 192 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 19 192 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 192 247
  (Polychromatic418967fa.accept_15_3_12_7_1_1346 18 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 192 247 (accept_3_3 17 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 192 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 16 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 192 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 15 192 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 192 247 (accept_3_3 14 192 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 192 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 13 192 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 192 247
  (Polychromatic418967fa.accept_7_5_3_2_1_249 12 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 192 247 (accept_3_3 11 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 192 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 10 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 192 247 (Polychromatic418967fa.accept_10_9_2_7_1_1096 9 192 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 192 247 (accept_3_3 8 192 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 192 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 7 192 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 192 247
  (Polychromatic418967fa.accept_7_6_3_2_1_461 6 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 192 247 (accept_3_3 5 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  192 247 (Polychromatic418967fa.accept_10_4_2_7_1_373 4 192 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 192 247 (Polychromatic418967fa.accept_15_3_12_7_1_1346 3 192 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 192 247 (accept_3_3 2 192 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 192 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 1 192 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 192
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 57 191 247 (Eq.refl Bool.true) (allA_of_3_1 57
  191 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 58 190 247 (Eq.refl Bool.true) (allA_succ_of_gcd 57 190
  247 19 3 10 13 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56
  190 247 (accept_3_3 56 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 190 247
  (Polychromatic418967fa.accept_7_6_1_2_1_230 55 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 190 247 (Polychromatic418967fa.accept_26_2_8_13_1_14982 54 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 190 247 (accept_3_3 53 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 190 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 52 190 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 190 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 51 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 190 247 (accept_3_3 50 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 190 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 190 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 48 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 190 247 (accept_3_3 47 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 190 247 (Polychromatic418967fa.accept_15_1_10_7_1_4087 46 190 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 190 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 45 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 190 247 (accept_3_3 44 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 190 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 43 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 190 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 42 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 190 247 (accept_3_3 41 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 190 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 40 190 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 190 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 190 247 19 2 10 13 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 190 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 190 247
  (Polychromatic418967fa.accept_16_4_14_7_1_5641 36 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 190 247 (accept_3_3 35 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 190 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 34 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 190 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 190 247 (accept_3_3 32 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 190 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 31 190 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 190 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 30 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 190 247 (accept_3_3 29 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 190 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 28 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 190 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 27 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 190 247 (accept_3_3 26 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 190 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 190 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 190 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 24 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 190 247 (accept_3_3 23 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 190 247 (Polychromatic418967fa.accept_18_4_10_13_1_5883 22 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 190 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 190 247 (accept_3_3 20 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 19 190 247 19 1 10 13 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 18 190 247 (Polychromatic418967fa.accept_15_3_10_7_1_2196 18 190
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 190 247 (accept_3_3 17 190
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 190 247
  (Polychromatic418967fa.accept_9_7_1_4_1_217 16 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 190 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 15 190 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 190 247 (accept_3_3 14 190 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 190 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 190 247 (Polychromatic418967fa.accept_9_3_1_4_1_216
  12 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 190 247 (accept_3_3 11
  190 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 190 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 10 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 190 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 190 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 190 247 (accept_3_3 8 190 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 7 190 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 7 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 190 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 6
  190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 190 247 (accept_3_3 5 190
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 190 247
  (Polychromatic418967fa.accept_12_4_10_7_1_149 4 190 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 190 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 3 190 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 190 247 (accept_3_3 2 190 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 190 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 190 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 190 247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 59 189 247 (Eq.refl Bool.true) (allA_succ_of_accept 58 189 247 (Polychromatic418967fa.accept_4_2_1_3_1_27
  58 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 189 247
  (Polychromatic418967fa.accept_16_9_13_7_1_1509 57 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 189 247 (accept_3_3 56 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 189 247 (Polychromatic418967fa.accept_17_4_2_9_1_3896 55 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 189 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 189 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 189 247 (accept_3_3 53 189 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 189 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 189 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 189 247
  (Polychromatic418967fa.accept_12_3_9_7_1_472 51 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 189 247 (accept_3_3 50 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 189 247 (Polychromatic418967fa.accept_25_24_14_22_1_14981 49 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 189 247 (Polychromatic418967fa.accept_10_8_9_7_1_1118 48 189 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 189 247 (accept_3_3 47 189 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 189 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 189 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 189 247
  (Polychromatic418967fa.accept_17_11_2_9_1_6358 45 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 189 247 (accept_3_3 44 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 189 247 (Polychromatic418967fa.accept_15_13_9_7_1_2194 43 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 189 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 189 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 189 247 (accept_3_3 41 189 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 189 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 189 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 189 247
  (Polychromatic418967fa.accept_12_3_9_7_1_472 39 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 189 247 (accept_3_3 38 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 189 247 (Polychromatic418967fa.accept_20_17_9_7_1_13576 37 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 189 247 (Polychromatic418967fa.accept_16_4_13_7_1_4522 36 189 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 189 247 (accept_3_3 35 189 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 189 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 189 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 189 247
  (Polychromatic418967fa.accept_14_5_7_9_1_3828 33 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 189 247 (accept_3_3 32 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 189 247 (Polychromatic418967fa.accept_15_1_9_7_1_3130 31 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 189 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 189 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 189 247 (accept_3_3 29 189 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 189 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 189 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 189 247
  (Polychromatic418967fa.accept_12_3_9_7_1_472 27 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 189 247 (accept_3_3 26 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 189 247 (Polychromatic418967fa.accept_16_9_13_7_1_1509 25 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 189 247 (Polychromatic418967fa.accept_17_7_2_9_1_6396 24 189 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 189 247 (accept_3_3 23 189 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 189 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 189 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 189 247
  (Polychromatic418967fa.accept_17_4_2_9_1_3896 21 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 189 247 (accept_3_3 20 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 189 247 (Polychromatic418967fa.accept_11_8_2_5_1_1769 19 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 189 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 189 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 189 247 (accept_3_3 17 189 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 189 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 189 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 189 247
  (Polychromatic418967fa.accept_12_3_9_7_1_472 15 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 189 247 (accept_3_3 14 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 189 247 (Polychromatic418967fa.accept_15_13_9_7_1_2194 13 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 189 247 (Polychromatic418967fa.accept_10_2_9_7_1_720 12 189 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 189 247 (accept_3_3 11 189 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 189 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 189 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 189 247
  (Polychromatic418967fa.accept_16_9_13_7_1_1509 9 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 189 247 (accept_3_3 8 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  189 247 (Polychromatic418967fa.accept_17_7_2_9_1_6396 7 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 189 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 189 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 189 247 (accept_3_3 5 189 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 189 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 189 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 189 247
  (Polychromatic418967fa.accept_12_3_9_7_1_472 3 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 189 247 (accept_3_3 2 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  189 247 (Polychromatic418967fa.accept_15_1_9_7_1_3130 1 189 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 189 247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 60 188 247
  (Eq.refl Bool.true) (allA_of_3_1 60 188 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 61 187 247 (Eq.refl
  Bool.true) (allA_succ_of_accept 60 187 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 60 187 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 187 247 (accept_3_3 59 187 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 187 247 (Polychromatic418967fa.accept_18_4_7_13_1_3303 58 187 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 187 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 57 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 187 247 (accept_3_3 56 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 187 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 55 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 187 247 (Polychromatic418967fa.accept_23_8_3_17_1_14980 54 187 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 187 247 (accept_3_3 53 187 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 187 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 52 187 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 187 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 51 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 187 247 (accept_3_3 50 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 187 247 (Polychromatic418967fa.accept_14_7_5_9_1_2911 49 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 187 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 48 187 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 187 247 (accept_3_3 47 187 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 187 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 46 187 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 187 247
  (Polychromatic418967fa.accept_7_3_5_2_1_17 45 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 187 247 (accept_3_3 44 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 187 247 (Polychromatic418967fa.accept_21_1_19_16_1_2901 43 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 187 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 42 187 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 187 247 (accept_3_3 41 187 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 187 247 (Polychromatic418967fa.accept_18_4_7_13_1_3303 40 187 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 187 247
  (Polychromatic418967fa.accept_7_4_5_2_1_243 39 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 187 247 (accept_3_3 38 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 187 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 37 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 187 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 36 187 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 187 247 (accept_3_3 35 187 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 187 247 (Polychromatic418967fa.accept_16_2_11_7_1_2352 34 187 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 187 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 33 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 187 247 (accept_3_3 32 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 187 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 31 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 187 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 30 187 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 187 247 (accept_3_3 29 187 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 187 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 28 187 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 187 247
  (Polychromatic418967fa.accept_24_3_19_7_1_11602 27 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 187 247 (accept_3_3 26 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 187 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 25 187 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 187 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 24 187 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 187 247 (accept_3_3 23 187 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 187 247
  (Polychromatic418967fa.accept_18_4_7_13_1_3303 22 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 187 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 21 187 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 187 247 (accept_3_3 20 187 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 187 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 19 187 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 187 247 (Polychromatic418967fa.accept_7_4_5_2_1_243
  18 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 187 247 (accept_3_3 17
  187 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 187 247
  (Polychromatic418967fa.accept_22_16_11_5_1_11827 16 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 187 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 15 187 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 187 247 (accept_3_3 14 187 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 187 247 (Polychromatic418967fa.accept_21_13_19_16_1_721 13 187 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 187 247
  (Polychromatic418967fa.accept_8_4_3_7_1_491 12 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 187 247 (accept_3_3 11 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 187 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 10 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 187 247 (Polychromatic418967fa.accept_22_9_11_5_1_7061 9 187 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 187 247 (accept_3_3 8 187 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 187 247 (Polychromatic418967fa.accept_14_7_5_9_1_2911 7 187 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 187 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 6 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 187 247 (accept_3_3 5 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  187 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 4 187 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 187 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 3 187 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 187 247 (accept_3_3 2 187 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 187 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 1 187 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 187
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 62 186 247 (Eq.refl Bool.true)
  (allA_succ_of_accept 61 186 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 186 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 186 247 (Polychromatic418967fa.accept_22_16_10_5_1_13491 60
  186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 186 247 (accept_3_3 59
  186 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 186 247
  (Polychromatic418967fa.accept_14_2_4_9_1_2121 58 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 186 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 186 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 186 247 (accept_3_3 56 186 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 186 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 55 186 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 186 247 (Polychromatic418967fa.accept_7_5_4_2_1_235
  54 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 186 247 (accept_3_3 53
  186 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 186 247
  (Polychromatic418967fa.accept_9_7_6_4_1_483 52 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 186 247 (Polychromatic418967fa.accept_10_1_6_7_1_710 51 186 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 186 247 (accept_3_3 50 186 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 186 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 186 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 186 247 (Polychromatic418967fa.accept_7_6_4_2_1_236
  48 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 186 247 (accept_3_3 47
  186 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 186 247
  (Polychromatic418967fa.accept_9_1_6_4_1_49 46 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 186 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 186 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 186 247 (accept_3_3 44 186 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 186 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 43 186 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 186 247
  (Polychromatic418967fa.accept_15_12_6_7_1_1353 42 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 186 247 (accept_3_3 41 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 186 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 40 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 186 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 39 186 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 186 247 (accept_3_3 38 186 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 186 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 186 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 186 247
  (Polychromatic418967fa.accept_20_16_6_7_1_10779 36 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 186 247 (accept_3_3 35 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 186 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 34 186 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 186 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 186 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 186 247 (accept_3_3 32 186 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 186 247 (Polychromatic418967fa.accept_10_1_6_7_1_710
  31 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 186 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 30 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 186 247 (accept_3_3 29 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 186 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 28 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 186 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 27 186 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 186 247 (accept_3_3 26 186 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 186 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 186 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 186 247
  (Polychromatic418967fa.accept_21_3_18_16_1_7331 24 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 186 247 (accept_3_3 23 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 186 247 (Polychromatic418967fa.accept_26_22_4_13_1_14979 22 186 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 186 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 21
  186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 186 247 (accept_3_3 20
  186 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 186 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 19 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 186 247 (Polychromatic418967fa.accept_27_18_24_4_1_14978 18 186 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 186 247 (accept_3_3 17 186 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 186 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 16 186 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 186 247
  (Polychromatic418967fa.accept_11_4_10_5_1_1202 15 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 186 247 (accept_3_3 14 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 186 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 186 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 12 186 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 186 247 (accept_3_3 11 186 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 186 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 10 186 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 186 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 186 247 (accept_3_3 8 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  186 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 7 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 186 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 6 186 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 186 247 (accept_3_3 5 186 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 186 247 (Polychromatic418967fa.accept_11_4_10_5_1_1202 4 186 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 186 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 3 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 186 247 (accept_3_3 2 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  186 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 186 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 186 247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 63 185 247
  (Eq.refl Bool.true) (allA_of_3_1 63 185 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 64 184 247 (Eq.refl
  Bool.true) (allA_succ_of_accept 63 184 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 63 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 184 247 (accept_3_3 62 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 184 247 (Polychromatic418967fa.accept_10_1_4_7_1_374 61 184 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 184 247
  (Polychromatic418967fa.accept_14_4_2_9_1_2092 60 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 184 247 (accept_3_3 59 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 184 247 (Polychromatic418967fa.accept_11_3_8_5_1_336 58 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 184 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 57 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 184 247 (accept_3_3 56 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 184 247 (Polychromatic418967fa.accept_15_10_4_7_1_3127 55 184 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 184 247
  (Polychromatic418967fa.accept_22_10_8_5_1_11866 54 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 184 247 (accept_3_3 53 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 184 247 (Polychromatic418967fa.accept_10_2_4_7_1_352 52 184 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 184 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 51 184 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 184 247 (accept_3_3 50 184 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 184 247 (Polychromatic418967fa.accept_14_7_2_9_1_2093
  49 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 184 247
  (Polychromatic418967fa.accept_15_3_4_7_1_1352 48 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 184 247 (accept_3_3 47 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 184 247 (Polychromatic418967fa.accept_11_2_8_5_1_1219 46 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 184 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 45 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 184 247 (accept_3_3 44 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 184 247 (Polychromatic418967fa.accept_10_3_4_7_1_353 43 184 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 184 247
  (Polychromatic418967fa.accept_10_2_4_7_1_352 42 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 184 247 (accept_3_3 41 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 184 247 (Polychromatic418967fa.accept_15_10_4_7_1_3127 40 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 184 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 39 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 184 247 (accept_3_3 38 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 184 247 (Polychromatic418967fa.accept_20_17_4_7_1_4808 37 184 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 184 247
  (Polychromatic418967fa.accept_11_3_8_5_1_336 36 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 184 247 (accept_3_3 35 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 184 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 34 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 184 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 33 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 184 247 (accept_3_3 32 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 184 247 (Polychromatic418967fa.accept_10_1_4_7_1_374 31 184 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 184 247
  (Polychromatic418967fa.accept_28_2_16_23_1_14977 30 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 184 247 (accept_3_3 29 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 184 247 (Polychromatic418967fa.accept_16_12_8_7_1_4530 28 184 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 184 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 27 184 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 184 247 (accept_3_3 26 184 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 184 247 (Polychromatic418967fa.accept_11_3_8_5_1_336
  25 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 184 247
  (Polychromatic418967fa.accept_11_2_8_5_1_1219 24 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 184 247 (accept_3_3 23 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 184 247 (Polychromatic418967fa.accept_10_2_4_7_1_352 22 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 184 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 21 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 184 247 (accept_3_3 20 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 184 247 (Polychromatic418967fa.accept_22_19_8_5_1_11841 19 184 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 184 247
  (Polychromatic418967fa.accept_14_4_2_9_1_2092 18 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 184 247 (accept_3_3 17 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 184 247 (Polychromatic418967fa.accept_25_16_9_22_1_7874 16 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 184 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 15 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 184 247 (accept_3_3 14 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 184 247 (Polychromatic418967fa.accept_10_3_4_7_1_353 13 184 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 184 247
  (Polychromatic418967fa.accept_10_2_4_7_1_352 12 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 184 247 (accept_3_3 11 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 184 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 10 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 184 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 9 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 184 247 (accept_3_3 8 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 184 247 (Polychromatic418967fa.accept_14_7_2_9_1_2093 7 184 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 184 247
  (Polychromatic418967fa.accept_25_6_9_22_1_14976 6 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 184 247 (accept_3_3 5 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  184 247 (Polychromatic418967fa.accept_14_4_2_9_1_2092 4 184 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 184 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 3 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 184 247 (accept_3_3 2 184 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 184 247 (Polychromatic418967fa.accept_10_1_4_7_1_374 1 184 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 184
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 65 183 247 (Eq.refl Bool.true)
  (allA_succ_of_accept 64 183 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 183 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 183 247 (Polychromatic418967fa.accept_18_9_3_13_1_5905 63 183
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 183 247 (accept_3_3 62 183
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 183 247
  (Polychromatic418967fa.accept_9_7_3_4_1_218 61 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 183 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 60 183 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 183 247 (accept_3_3 59 183 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 183 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 183 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 183 247 (Polychromatic418967fa.accept_12_9_3_7_1_924
  57 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 183 247 (accept_3_3 56
  183 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 183 247
  (Polychromatic418967fa.accept_7_6_1_2_1_230 55 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 183 247 (Polychromatic418967fa.accept_10_4_3_7_1_1110 54 183 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 183 247 (accept_3_3 53 183 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 183 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 183 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 183 247 (Polychromatic418967fa.accept_9_6_3_4_1_477
  51 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 183 247 (accept_3_3 50
  183 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 183 247
  (Polychromatic418967fa.accept_15_4_3_7_1_713 49 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 183 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 48 183 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 183 247 (accept_3_3 47 183 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 183 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 183 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 183 247 (Polychromatic418967fa.accept_7_3_1_2_1_247
  45 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 183 247 (accept_3_3 44
  183 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 183 247
  (Polychromatic418967fa.accept_9_7_3_4_1_218 43 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 183 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 42 183 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 183 247 (accept_3_3 41 183 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 183 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 183 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 183 247
  (Polychromatic418967fa.accept_17_5_13_9_1_9018 39 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 183 247 (accept_3_3 38 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 183 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 37 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 183 247 (Polychromatic418967fa.accept_10_6_3_7_1_2197 36 183 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 183 247 (accept_3_3 35 183 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 183 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 183 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 183 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 33 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 183 247 (accept_3_3 32 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 183 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 31 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 183 247 (Polychromatic418967fa.accept_18_12_3_13_1_4494 30 183 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 183 247 (accept_3_3 29 183 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 183 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 183 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 183 247
  (Polychromatic418967fa.accept_7_6_1_2_1_230 27 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 183 247 (accept_3_3 26 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 183 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 25 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 183 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 24 183 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 183 247 (accept_3_3 23 183 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 183 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 183 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 183 247
  (Polychromatic418967fa.accept_12_9_3_7_1_924 21 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 183 247 (accept_3_3 20 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 183 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 19 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 183 247 (Polychromatic418967fa.accept_21_18_15_16_1_2917 18 183 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 183 247 (accept_3_3 17 183 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 183 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 183 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 183 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 15 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 183 247 (accept_3_3 14 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 183 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 13 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 183 247 (Polychromatic418967fa.accept_15_12_3_7_1_4123 12 183 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 183 247 (accept_3_3 11 183 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 183 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 183 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 183 247
  (Polychromatic418967fa.accept_11_9_7_5_1_749 9 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 183 247 (accept_3_3 8 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  183 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 7 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 183 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 6 183 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 183 247 (accept_3_3 5 183 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 183 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 183 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 183 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 3 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 183 247 (accept_3_3 2 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  183 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 1 183 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 183 247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 66 182 247
  (Eq.refl Bool.true) (allA_of_3_1 66 182 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 67 181 247 (Eq.refl
  Bool.true) (allA_succ_of_accept 66 181 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 181 247 (accept_3_3 65 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 181 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 64 181 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 181 247
  (Polychromatic418967fa.accept_24_15_13_7_1_11652 63 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 181 247 (accept_3_3 62 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 181 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 61 181 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 181 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 60 181 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 181 247 (accept_3_3 59 181 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 181 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 58
  181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 181 247
  (Polychromatic418967fa.accept_7_1_6_2_1_18 57 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 181 247 (accept_3_3 56 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 181 247 (Polychromatic418967fa.accept_15_10_1_7_1_5207 55 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 181 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 181 247 (accept_3_3 53 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 181 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 52 181 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 181 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 51 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 181 247 (accept_3_3 50 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 181 247 (Polychromatic418967fa.accept_21_7_13_16_1_9068 49 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 181 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 48 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 181 247 (accept_3_3 47 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 181 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 181 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 181 247
  (Polychromatic418967fa.accept_7_3_6_2_1_90 45 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 181 247 (accept_3_3 44 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 181 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 43 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 181 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 181 247 (accept_3_3 41 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 181 247 (Polychromatic418967fa.accept_15_10_1_7_1_5207 40 181 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 181 247
  (Polychromatic418967fa.accept_7_4_6_2_1_451 39 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 181 247 (accept_3_3 38 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 181 247 (Polychromatic418967fa.accept_17_3_11_9_1_5100 37 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 181 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 36 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 181 247 (accept_3_3 35 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 181 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 181 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 181 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 33 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 181 247 (accept_3_3 32 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 181 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 31 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 181 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 181 247 (accept_3_3 29 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 181 247 (Polychromatic418967fa.accept_16_12_5_7_1_2360 28 181 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 181 247
  (Polychromatic418967fa.accept_16_11_5_7_1_2395 27 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 181 247 (accept_3_3 26 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 181 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 25 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 181 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 24 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 181 247 (accept_3_3 23 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 181 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 181 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 181 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 21 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 181 247 (accept_3_3 20 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 181 247 (Polychromatic418967fa.accept_17_2_11_9_1_1739 19 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 181 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 181 247 (accept_3_3 17 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 181 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 16 181 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 181 247
  (Polychromatic418967fa.accept_7_1_6_2_1_18 15 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 181 247 (accept_3_3 14 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 181 247 (Polychromatic418967fa.accept_25_13_6_22_1_11466 13 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 181 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 12 181 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 181 247 (accept_3_3 11 181 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 181 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 181 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 181 247
  (Polychromatic418967fa.accept_15_9_1_7_1_1350 9 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 181 247 (accept_3_3 8 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  181 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 7 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 181 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 181 247 (accept_3_3 5 181 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 181 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 4 181 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 181 247
  (Polychromatic418967fa.accept_7_3_6_2_1_90 3 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 181 247 (accept_3_3 2 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  181 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 1 181 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 181 247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 68 180
  247 (Eq.refl Bool.true) (allA_succ_of_accept 67 180 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 67 180 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 180 247
  (Polychromatic418967fa.accept_7_3_5_2_1_17 66 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 180 247 (accept_3_3 65 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 180 247 (Polychromatic418967fa.accept_17_13_10_9_1_946 64 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 180 247 (Polychromatic418967fa.accept_14_7_12_9_1_2926 63 180 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 180 247 (accept_3_3 62 180 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 180 247 (Polychromatic418967fa.accept_16_13_4_7_1_1537 61 180
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 180 247
  (Polychromatic418967fa.accept_7_4_5_2_1_243 60 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 180 247 (accept_3_3 59 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 180 247 (Polychromatic418967fa.accept_25_8_5_22_1_14975 58 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 180 247 (Polychromatic418967fa.accept_23_11_19_17_1_14974 57 180 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 180 247 (accept_3_3 56 180 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 180 247 (Polychromatic418967fa.accept_22_11_4_5_1_14973 55 180
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 180 247
  (Polychromatic418967fa.accept_11_10_4_5_1_359 54 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 180 247 (accept_3_3 53 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 180 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 52 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 180 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 51 180 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 180 247 (accept_3_3 50 180 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 180 247 (Polychromatic418967fa.accept_14_7_12_9_1_2926 49 180 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 180 247
  (Polychromatic418967fa.accept_21_6_12_16_1_10582 48 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 180 247 (accept_3_3 47 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 180 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 46 180 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 180 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 45 180 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 180 247 (accept_3_3 44 180 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 180 247 (Polychromatic418967fa.accept_8_3_4_7_1_475
  43 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 180 247
  (Polychromatic418967fa.accept_24_18_12_7_1_14861 42 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 180 247 (accept_3_3 41 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 180 247 (Polychromatic418967fa.accept_16_8_4_7_1_3390 40 180 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 180 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 39 180 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 180 247 (accept_3_3 38 180 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 180 247
  (Polychromatic418967fa.accept_17_3_10_9_1_8970 37 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 180 247 (Polychromatic418967fa.accept_23_13_19_17_1_4984 36 180 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 180 247 (accept_3_3 35 180 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 180 247 (Polychromatic418967fa.accept_22_12_4_5_1_14972 34 180 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 180 247
  (Polychromatic418967fa.accept_17_16_10_9_1_11361 33 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 180 247 (accept_3_3 32 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 180 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 31 180 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 180 247 (Polychromatic418967fa.accept_16_14_4_7_1_2380 30 180
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 180 247 (accept_3_3 29 180
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 180 247
  (Polychromatic418967fa.accept_16_12_4_7_1_3391 28 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 180 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 27 180 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 180 247 (accept_3_3 26 180 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 180 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 25 180 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 180 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 24
  180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 180 247 (accept_3_3 23
  180 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 180 247
  (Polychromatic418967fa.accept_27_22_18_4_1_11207 22 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 180 247 (Polychromatic418967fa.accept_11_10_4_5_1_359 21 180 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 180 247 (accept_3_3 20 180 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 180 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 19 180 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 180 247
  (Polychromatic418967fa.accept_7_4_5_2_1_243 18 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 180 247 (accept_3_3 17 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 180 247 (Polychromatic418967fa.accept_17_16_10_9_1_11361 16 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 180 247 (Polychromatic418967fa.accept_22_15_4_5_1_14971 15 180 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 180 247 (accept_3_3 14 180 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 180 247
  (Polychromatic418967fa.accept_16_13_4_7_1_1537 13 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 180 247 (Polychromatic418967fa.accept_16_12_4_7_1_3391 12 180 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 180 247 (accept_3_3 11 180 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 180 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 10 180 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 180 247
  (Polychromatic418967fa.accept_21_9_12_16_1_13518 9 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 180 247 (accept_3_3 8 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 180 247 (Polychromatic418967fa.accept_14_7_12_9_1_2926 7 180 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 180 247 (Polychromatic418967fa.accept_21_6_12_16_1_10582 6 180
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 180 247 (accept_3_3 5 180 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 180 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 4
  180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 180 247
  (Polychromatic418967fa.accept_7_3_5_2_1_17 3 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 180 247 (accept_3_3 2 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  180 247 (Polychromatic418967fa.accept_17_1_10_9_1_3884 1 180 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 180 247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 69 179
  247 (Eq.refl Bool.true) (allA_of_3_1 69 179 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 70 178 247
  (Eq.refl Bool.true) (allA_succ_of_accept 69 178 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 178 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 178 247 (accept_3_3 68 178 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 178 247 (Polychromatic418967fa.accept_17_16_8_9_1_1772 67 178
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 178 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 66 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 178 247 (accept_3_3 65 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 178 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 64 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 178 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 63 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 178 247 (accept_3_3 62 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 178 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 178 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 178 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 60 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 178 247 (accept_3_3 59 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 178 247 (Polychromatic418967fa.accept_25_8_3_22_1_14890 58 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 178 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 178 247 (accept_3_3 56 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 178 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 55 178 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 178 247
  (Polychromatic418967fa.accept_7_5_3_2_1_249 54 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 178 247 (accept_3_3 53 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 178 247 (Polychromatic418967fa.accept_11_8_2_5_1_1769 52 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 178 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 51 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 178 247 (accept_3_3 50 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 178 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 178 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 178 247
  (Polychromatic418967fa.accept_7_6_3_2_1_461 48 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 178 247 (accept_3_3 47 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 178 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 46 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 178 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 178 247 (accept_3_3 44 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 178 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 43 178 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 178 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 42 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 178 247 (accept_3_3 41 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 178 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 40 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 178 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 39 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 178 247 (accept_3_3 38 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 178 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 178 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 178 247
  (Polychromatic418967fa.accept_7_1_3_2_1_13 36 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 178 247 (accept_3_3 35 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 178 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 34 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 178 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 178 247 (accept_3_3 32 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 178 247 (Polychromatic418967fa.accept_20_11_18_7_1_1100 31 178 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 178 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 30 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 178 247 (accept_3_3 29 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 178 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 28 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 178 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 27 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 178 247 (accept_3_3 26 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 178 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 178 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 178 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 24 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 178 247 (accept_3_3 23 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 178 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 22 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 178 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 178 247 (accept_3_3 20 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 178 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 19 178 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 178 247
  (Polychromatic418967fa.accept_17_1_8_9_1_1810 18 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 178 247 (accept_3_3 17 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 178 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 16 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 178 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 15 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 178 247 (accept_3_3 14 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 178 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 178 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 178 247
  (Polychromatic418967fa.accept_7_5_3_2_1_249 12 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 178 247 (accept_3_3 11 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 178 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 10 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 178 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 178 247 (accept_3_3 8 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 178 247 (Polychromatic418967fa.accept_21_7_10_16_1_4338 7 178 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 178 247
  (Polychromatic418967fa.accept_7_6_3_2_1_461 6 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 178 247 (accept_3_3 5 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  178 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 4 178 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 178 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 3 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 178 247 (accept_3_3 2 178 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 178 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 178 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 178
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 71 177 247 (Eq.refl Bool.true)
  (allA_succ_of_accept 70 177 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 177 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 177 247 (Polychromatic418967fa.accept_20_9_17_7_1_4748 69 177
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 177 247 (accept_3_3 68 177
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 177 247
  (Polychromatic418967fa.accept_21_4_9_16_1_7355 67 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 177 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 177 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 177 247 (accept_3_3 65 177 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 177 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 177 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 177 247 (Polychromatic418967fa.accept_12_3_9_7_1_472
  63 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 177 247 (accept_3_3 62
  177 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 177 247
  (Polychromatic418967fa.accept_9_7_6_4_1_483 61 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 177 247 (Polychromatic418967fa.accept_22_16_1_5_1_14970 60 177 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 177 247 (accept_3_3 59 177 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 177 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 177 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 177 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 57 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 177 247 (accept_3_3 56 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 177 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 55 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 177 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 177 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 177 247 (accept_3_3 53 177 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 177 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 177 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 177 247
  (Polychromatic418967fa.accept_12_3_9_7_1_472 51 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 177 247 (accept_3_3 50 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 177 247 (Polychromatic418967fa.accept_15_4_12_7_1_3115 49 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 177 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 48 177 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 177 247 (accept_3_3 47 177 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 177 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 177 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 177 247
  (Polychromatic418967fa.accept_21_3_9_16_1_10597 45 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 177 247 (accept_3_3 44 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 177 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 43 177 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 177 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 177 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 177 247 (accept_3_3 41 177 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 177 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 40
  177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 177 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 39 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 177 247 (accept_3_3 38 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 177 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 37 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 177 247 (Polychromatic418967fa.accept_15_6_12_7_1_1360 36 177 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 177 247 (accept_3_3 35 177 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 177 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 177 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 177 247
  (Polychromatic418967fa.accept_15_3_12_7_1_1346 33 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 177 247 (accept_3_3 32 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 177 247 (Polychromatic418967fa.accept_21_10_9_16_1_9073 31 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 177 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 177 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 177 247 (accept_3_3 29 177 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 177 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 177 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 177 247
  (Polychromatic418967fa.accept_12_3_9_7_1_472 27 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 177 247 (accept_3_3 26 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 177 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 25 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 177 247 (Polychromatic418967fa.accept_16_8_1_7_1_2355 24 177 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 177 247 (accept_3_3 23 177 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 177 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 177 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 177 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 21 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 177 247 (accept_3_3 20 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 177 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 19 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 177 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 177 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 177 247 (accept_3_3 17 177 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 177 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 177 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 177 247
  (Polychromatic418967fa.accept_12_3_9_7_1_472 15 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 177 247 (accept_3_3 14 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 177 247 (Polychromatic418967fa.accept_21_13_9_16_1_5860 13 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 177 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 12 177 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 177 247 (accept_3_3 11 177 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 177 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 177 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 177 247
  (Polychromatic418967fa.accept_20_9_17_7_1_4748 9 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 177 247 (accept_3_3 8 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  177 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 7 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 177 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 177 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 177 247 (accept_3_3 5 177 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 177 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 177 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 177 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 3 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 177 247 (accept_3_3 2 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  177 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 1 177 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 177 247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 72
  176 247 (Eq.refl Bool.true) (allA_of_3_1 72 176 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 73 175 247
  (Eq.refl Bool.true) (allA_succ_of_accept 72 175 247 (Polychromatic418967fa.accept_10_2_5_7_1_1124 72 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 175 247 (accept_3_3 71 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 175 247 (Polychromatic418967fa.accept_11_4_10_5_1_1202 70 175
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 175 247
  (Polychromatic418967fa.accept_21_6_7_16_1_9035 69 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 175 247 (accept_3_3 68 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 175 247 (Polychromatic418967fa.accept_16_3_15_7_1_3417 67 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 175 247 (Polychromatic418967fa.accept_21_3_7_16_1_11967 66 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 175 247 (accept_3_3 65 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 175 247 (Polychromatic418967fa.accept_15_4_10_7_1_1356 64 175
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 175 247
  (Polychromatic418967fa.accept_10_3_5_7_1_330 63 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 175 247 (accept_3_3 62 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 175 247 (Polychromatic418967fa.accept_11_6_10_5_1_341 61 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 175 247 (Polychromatic418967fa.accept_22_16_21_5_1_14969 60 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 175 247 (accept_3_3 59 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 175 247 (Polychromatic418967fa.accept_10_8_5_7_1_358 58 175
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 175 247
  (Polychromatic418967fa.accept_15_12_10_7_1_1357 57 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 175 247 (accept_3_3 56 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 175 247 (Polychromatic418967fa.accept_21_13_7_16_1_7351 55 175 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 175 247 (Polychromatic418967fa.accept_14_12_7_9_1_726
  54 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 175 247 (accept_3_3 53
  175 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 175 247
  (Polychromatic418967fa.accept_10_2_5_7_1_1124 52 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 175 247 (Polychromatic418967fa.accept_16_3_15_7_1_3417 51 175 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 175 247 (accept_3_3 50 175 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 175 247 (Polychromatic418967fa.accept_15_4_10_7_1_1356 49 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 175 247
  (Polychromatic418967fa.accept_10_8_5_7_1_358 48 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 175 247 (accept_3_3 47 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 175 247 (Polychromatic418967fa.accept_15_1_10_7_1_4087 46 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 175 247 (Polychromatic418967fa.accept_20_5_15_7_1_7869 45 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 175 247 (accept_3_3 44 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 175 247 (Polychromatic418967fa.accept_10_3_5_7_1_330 43 175
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 175 247
  (Polychromatic418967fa.accept_10_2_5_7_1_1124 42 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 175 247 (accept_3_3 41 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 175 247 (Polychromatic418967fa.accept_14_12_7_9_1_726 40 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 175 247 (Polychromatic418967fa.accept_11_6_10_5_1_341 39 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 175 247 (accept_3_3 38 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 175 247 (Polychromatic418967fa.accept_11_4_10_5_1_1202 37 175
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 175 247
  (Polychromatic418967fa.accept_27_9_13_4_1_7170 36 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 175 247 (accept_3_3 35 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 175 247 (Polychromatic418967fa.accept_15_4_10_7_1_1356 34 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 175 247 (Polychromatic418967fa.accept_10_3_5_7_1_330 33 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 175 247 (accept_3_3 32 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 175 247 (Polychromatic418967fa.accept_15_1_10_7_1_4087 31 175
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 175 247
  (Polychromatic418967fa.accept_14_2_7_9_1_2937 30 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 175 247 (accept_3_3 29 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 175 247 (Polychromatic418967fa.accept_10_8_5_7_1_358 28 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 175 247 (Polychromatic418967fa.accept_15_12_10_7_1_1357 27 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 175 247 (accept_3_3 26 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 175 247 (Polychromatic418967fa.accept_20_5_15_7_1_7869 25 175
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 175 247
  (Polychromatic418967fa.accept_16_8_15_7_1_5658 24 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 175 247 (accept_3_3 23 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 175 247 (Polychromatic418967fa.accept_10_2_5_7_1_1124 22 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 175 247 (Polychromatic418967fa.accept_20_1_15_7_1_3405 21 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 175 247 (accept_3_3 20 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 175 247 (Polychromatic418967fa.accept_14_5_7_9_1_3828 19 175
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 175 247
  (Polychromatic418967fa.accept_10_8_5_7_1_358 18 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 175 247 (accept_3_3 17 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 175 247 (Polychromatic418967fa.accept_14_2_7_9_1_2937 16 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 175 247 (Polychromatic418967fa.accept_11_4_10_5_1_1202 15 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 175 247 (accept_3_3 14 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 175 247 (Polychromatic418967fa.accept_10_3_5_7_1_330 13 175
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 175 247
  (Polychromatic418967fa.accept_10_2_5_7_1_1124 12 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 175 247 (accept_3_3 11 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 175 247 (Polychromatic418967fa.accept_20_10_15_7_1_6312 10 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 175 247 (Polychromatic418967fa.accept_21_9_7_16_1_5904 9 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 175 247 (accept_3_3 8 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 175 247 (Polychromatic418967fa.accept_17_7_5_9_1_7763 7 175 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 175 247
  (Polychromatic418967fa.accept_11_6_10_5_1_341 6 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 175 247 (accept_3_3 5 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  175 247 (Polychromatic418967fa.accept_11_4_10_5_1_1202 4 175 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 175 247 (Polychromatic418967fa.accept_10_3_5_7_1_330 3 175 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 175 247 (accept_3_3 2 175 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 175 247 (Polychromatic418967fa.accept_15_1_10_7_1_4087 1 175 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 175
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 74 174 247 (Eq.refl
  Bool.true) (allA_succ_of_accept 73 174 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 174 247 (Polychromatic418967fa.accept_10_2_4_7_1_352
  72 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 174 247 (accept_3_3 71
  174 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 174 247
  (Polychromatic418967fa.accept_9_7_3_4_1_218 70 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 69 174 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 174 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 174 247 (accept_3_3 68 174 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 174 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 67 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 174 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 66
  174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 174 247 (accept_3_3 65
  174 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 174 247
  (Polychromatic418967fa.accept_7_1_6_2_1_18 64 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 174 247 (Polychromatic418967fa.accept_10_3_4_7_1_353 63 174 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 174 247 (accept_3_3 62 174 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 174 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 174 247 (Polychromatic418967fa.accept_7_4_6_2_1_451
  60 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 174 247 (accept_3_3 59
  174 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 174 247
  (Polychromatic418967fa.accept_15_13_9_7_1_2194 58 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 174 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 174 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 174 247 (accept_3_3 56 174 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 174 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 55 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 174 247
  (Polychromatic418967fa.accept_21_12_6_16_1_5855 54 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 174 247 (accept_3_3 53 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 174 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 52 174 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 174 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 51 174 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 174 247 (accept_3_3 50 174 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 174 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 49
  174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 174 247
  (Polychromatic418967fa.accept_17_14_4_9_1_2792 48 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 174 247 (accept_3_3 47 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 174 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 46 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 174 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 174 247 (accept_3_3 44 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 174 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 43 174 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 174 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 42 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 174 247 (accept_3_3 41 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 174 247 (Polychromatic418967fa.accept_11_7_9_5_1_338 40 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 174 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 39 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 174 247 (accept_3_3 38 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 174 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 174 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 174 247
  (Polychromatic418967fa.accept_7_1_6_2_1_18 36 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 174 247 (accept_3_3 35 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 174 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 34 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 174 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 174 247 (accept_3_3 32 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 174 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 31 174 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 174 247
  (Polychromatic418967fa.accept_17_13_4_9_1_6390 30 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 174 247 (accept_3_3 29 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 174 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 28 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 174 247 (Polychromatic418967fa.accept_23_4_13_17_1_6664 27 174 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 174 247 (accept_3_3 26 174 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 174 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 174 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 174 247
  (Polychromatic418967fa.accept_7_3_6_2_1_90 24 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 174 247 (accept_3_3 23 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 174 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 22 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 174 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 174 247 (accept_3_3 20 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 174 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 19 174 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 174 247
  (Polychromatic418967fa.accept_7_4_6_2_1_451 18 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 174 247 (accept_3_3 17 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 174 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 16 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 174 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 15 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 174 247 (accept_3_3 14 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 174 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 174 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 174 247
  (Polychromatic418967fa.accept_10_2_4_7_1_352 12 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 174 247 (accept_3_3 11 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 174 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 10 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 174 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 174 247 (accept_3_3 8 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 174 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 7 174 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 174 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 6 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 174 247 (accept_3_3 5 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  174 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 4 174 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 174 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 3 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 174 247 (accept_3_3 2 174 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 174 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 174 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 174
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 75 173 247 (Eq.refl
  Bool.true) (allA_of_3_1 75 173 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 76 172 247 (Eq.refl Bool.true)
  (allA_succ_of_accept 75 172 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 75 172 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 172 247 (accept_3_3 74 172 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 172 247 (Polychromatic418967fa.accept_18_1_10_13_1_500 73 172 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 172 247
  (Polychromatic418967fa.accept_14_2_4_9_1_2121 72 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 172 247 (accept_3_3 71 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 172 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 70 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 172 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 69 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 172 247 (accept_3_3 68 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 172 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 67 172 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 172 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 66 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 172 247 (accept_3_3 65 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 172 247 (Polychromatic418967fa.accept_10_4_2_7_1_373 64 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 172 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 63 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 172 247 (accept_3_3 62 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 172 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 61 172 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 172 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 60 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 172 247 (accept_3_3 59 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 172 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 58 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 172 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 57 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 172 247 (accept_3_3 56 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 172 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 55 172 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 172 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 54 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 172 247 (accept_3_3 53 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 172 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 52 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 172 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 51 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 172 247 (accept_3_3 50 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 172 247 (Polychromatic418967fa.accept_10_9_2_7_1_1096 49 172 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 172 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 48 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 172 247 (accept_3_3 47 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 172 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 46 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 172 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 45 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 172 247 (accept_3_3 44 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 172 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 43 172 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 172 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 42 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 172 247 (accept_3_3 41 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 172 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 40 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 172 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 39 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 172 247 (accept_3_3 38 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 172 247 (Polychromatic418967fa.accept_16_5_12_7_1_3411 37 172 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 172 247
  (Polychromatic418967fa.accept_16_4_12_7_1_4475 36 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 172 247 (accept_3_3 35 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 172 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 34 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 172 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 33 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 172 247 (accept_3_3 32 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 172 247 (Polychromatic418967fa.accept_11_9_7_5_1_749 31 172 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 172 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 30 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 172 247 (accept_3_3 29 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 172 247 (Polychromatic418967fa.accept_17_11_2_9_1_6358 28 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 172 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 27 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 172 247 (accept_3_3 26 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 172 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 25 172 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 172 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 24 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 172 247 (accept_3_3 23 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 172 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 22 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 172 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 21 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 172 247 (accept_3_3 20 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 172 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 19 172 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 172 247
  (Polychromatic418967fa.accept_16_2_12_7_1_3410 18 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 172 247 (accept_3_3 17 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 172 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 16 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 172 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 15 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 172 247 (accept_3_3 14 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 172 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 13 172 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 172 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 12 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 172 247 (accept_3_3 11 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 172 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 10 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 172 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 9 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 172 247 (accept_3_3 8 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 172 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 7 172 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 172 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 6 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 172 247 (accept_3_3 5 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  172 247 (Polychromatic418967fa.accept_10_4_2_7_1_373 4 172 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 172 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 3 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 172 247 (accept_3_3 2 172 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 172 247 (Polychromatic418967fa.accept_18_1_10_13_1_500 1 172 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 172
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 77 171 247 (Eq.refl
  Bool.true) (allA_succ_of_gcd 76 171 247 19 4 9 13 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 171 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 75 171 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 171 247 (accept_3_3 74 171 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 171 247 (Polychromatic418967fa.accept_15_13_6_7_1_1369 73 171 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 171 247
  (Polychromatic418967fa.accept_15_12_6_7_1_1353 72 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 171 247 (accept_3_3 71 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 171 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 70 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 171 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 69 171 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 171 247 (accept_3_3 68 171 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 171 247 (Polychromatic418967fa.accept_11_1_6_5_1_1732 67 171 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 171 247
  (Polychromatic418967fa.accept_10_6_1_7_1_342 66 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 171 247 (accept_3_3 65 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 171 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 171 247 (Polychromatic418967fa.accept_16_15_11_7_1_6951 63 171 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 171 247 (accept_3_3 62 171 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 171 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 61 171 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 171 247
  (Polychromatic418967fa.accept_8_4_3_7_1_491 60 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 171 247 (accept_3_3 59 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 171 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 57 171 247 19 3 9 13 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 56 171 247 (accept_3_3 56 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 171 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 55 171 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 171 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 54 171 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 171 247 (accept_3_3 53 171 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 171 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 52
  171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 171 247
  (Polychromatic418967fa.accept_16_3_11_7_1_770 51 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 171 247 (accept_3_3 50 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 171 247 (Polychromatic418967fa.accept_17_15_1_9_1_10058 49 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 171 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 48 171 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 171 247 (accept_3_3 47 171 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 171 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 171 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 171 247
  (Polychromatic418967fa.accept_11_1_6_5_1_1732 45 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 171 247 (accept_3_3 44 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 171 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 43 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 171 247 (Polychromatic418967fa.accept_15_12_6_7_1_1353 42 171 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 171 247 (accept_3_3 41 171 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 171 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 171 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 171 247
  (Polychromatic418967fa.accept_18_3_9_13_1_1235 39 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 171 247 19 2 9 13 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 37 171 247 (Polychromatic418967fa.accept_16_5_11_7_1_5635 37 171 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 171 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 36 171 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 171 247 (accept_3_3 35 171 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 171 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 34
  171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 171 247
  (Polychromatic418967fa.accept_7_5_3_2_1_249 33 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 171 247 (accept_3_3 32 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 171 247 (Polychromatic418967fa.accept_15_1_6_7_1_6282 31 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 171 247 (Polychromatic418967fa.accept_20_10_11_7_1_4796 30 171 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 171 247 (accept_3_3 29 171 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 171 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 171 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 171 247
  (Polychromatic418967fa.accept_7_6_3_2_1_461 27 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 171 247 (accept_3_3 26 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 171 247 (Polychromatic418967fa.accept_17_8_1_9_1_7738 25 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 171 247 (Polychromatic418967fa.accept_10_4_1_7_1_371 24 171 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 171 247 (accept_3_3 23 171 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 171 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 171 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 171 247
  (Polychromatic418967fa.accept_11_10_6_5_1_1239 21 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 171 247 (accept_3_3 20 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 19
  171 247 19 1 9 13 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept
  18 171 247 (Polychromatic418967fa.accept_16_2_11_7_1_2352 18 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 171 247 (accept_3_3 17 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 171 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 171 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 171 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 15 171 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 171 247 (accept_3_3 14 171 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 171 247 (Polychromatic418967fa.accept_7_6_3_2_1_461
  13 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 171 247
  (Polychromatic418967fa.accept_7_5_3_2_1_249 12 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 171 247 (accept_3_3 11 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 171 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 171 247 (Polychromatic418967fa.accept_12_9_3_7_1_924 9 171 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 171 247 (accept_3_3 8 171 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 171 247 (Polychromatic418967fa.accept_21_7_3_16_1_7337 7 171 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 171 247
  (Polychromatic418967fa.accept_7_6_3_2_1_461 6 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 171 247 (accept_3_3 5 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  171 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 171 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 171 247 (Polychromatic418967fa.accept_16_3_11_7_1_770 3 171 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 171 247 (accept_3_3 2 171 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 171 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 1 171 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 171
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 78 170 247 (Eq.refl
  Bool.true) (allA_of_3_1 78 170 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 79 169 247 (Eq.refl Bool.true)
  (allA_succ_of_gcd 78 169 247 13 6 13 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 169 247 (accept_3_3 77 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 169 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 76 169 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 169 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 75 169 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 169 247 (accept_3_3 74 169 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 169 247 (Polychromatic418967fa.accept_7_3_1_2_1_247
  73 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 169 247
  (Polychromatic418967fa.accept_10_2_9_7_1_720 72 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 169 247 (accept_3_3 71 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 169 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 169 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 69 169 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 169 247 (accept_3_3 68 169 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 169 247 (Polychromatic418967fa.accept_16_3_9_7_1_6842 67 169 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 169 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 66 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 65 169 247 13 5 13 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 64 169 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 64 169 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 169 247 (Polychromatic418967fa.accept_15_3_4_7_1_1352
  63 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 169 247 (accept_3_3 62
  169 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 169 247
  (Polychromatic418967fa.accept_16_13_9_7_1_4532 61 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 169 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 60 169 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 169 247 (accept_3_3 59 169 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 169 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 169 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 169 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 57
  169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 169 247 (accept_3_3 56
  169 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 169 247
  (Polychromatic418967fa.accept_7_6_1_2_1_230 55 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 169 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 169 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 169 247 (accept_3_3 53 169 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 52 169 247 13 4 13 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 51 169 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 51 169 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 169 247 (accept_3_3 50 169 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 169 247 (Polychromatic418967fa.accept_21_7_1_16_1_9032 49 169
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 169 247
  (Polychromatic418967fa.accept_7_6_1_2_1_230 48 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 169 247 (accept_3_3 47 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 169 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 169 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 45 169 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 169 247 (accept_3_3 44 169 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 169 247 (Polychromatic418967fa.accept_11_10_4_5_1_359 43 169 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 169 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 42 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 169 247 (accept_3_3 41 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 169 247 (Polychromatic418967fa.accept_15_10_4_7_1_3127 40 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 39 169 247 13 3 13 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 38 169 247 (accept_3_3 38 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 169 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 37 169 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 169 247 (Polychromatic418967fa.accept_14_8_1_9_1_2085 36 169
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 169 247 (accept_3_3 35 169
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 169 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 34 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 169 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 33 169 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 169 247 (accept_3_3 32 169 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 169 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 31 169 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 169 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 30
  169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 169 247 (accept_3_3 29
  169 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 169 247
  (Polychromatic418967fa.accept_9_1_7_4_1_52 28 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 169 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 27 169 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 169 247 13 2 13 19 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 169 247 (Polychromatic418967fa.accept_15_10_4_7_1_3127
  25 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 169 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 24 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 169 247 (accept_3_3 23 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 169 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 169 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 21 169 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 169 247 (accept_3_3 20 169 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 169 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 19 169 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 169 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 18 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 169 247 (accept_3_3 17 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 169 247 (Polychromatic418967fa.accept_20_16_9_7_1_3402 16 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 169 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 15 169 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 169 247 (accept_3_3 14 169 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 13 169 247 13 1 13 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 12 169 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 12 169 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 169 247 (accept_3_3 11 169 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 169 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 10
  169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 169 247
  (Polychromatic418967fa.accept_22_9_15_5_1_10413 9 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 169 247 (accept_3_3 8 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  169 247 (Polychromatic418967fa.accept_21_7_1_16_1_9032 7 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 169 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 169 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 169 247 (accept_3_3 5 169 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 169 247 (Polychromatic418967fa.accept_18_4_7_13_1_3303 4 169 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 169 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 3 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 169 247 (accept_3_3 2 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  169 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 1 169 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 169 247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 80 168 247 (Eq.refl Bool.true) (allA_succ_of_accept 79 168 247 (Polychromatic418967fa.accept_9_7_6_4_1_483
  79 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 168 247
  (Polychromatic418967fa.accept_25_3_18_22_1_14968 78 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 168 247 (accept_3_3 77 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 168 247 (Polychromatic418967fa.accept_16_12_8_7_1_4530 76 168 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 168 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 75 168 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 168 247 (accept_3_3 74 168 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 168 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 73
  168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 168 247
  (Polychromatic418967fa.accept_15_12_3_7_1_4123 72 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 168 247 (accept_3_3 71 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 168 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 70 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 168 247 (Polychromatic418967fa.accept_10_9_8_7_1_714 69 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 168 247 (accept_3_3 68 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 168 247 (Polychromatic418967fa.accept_25_17_18_22_1_14967 67
  168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 168 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 66 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 168 247 (accept_3_3 65 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 168 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 64 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 168 247 (Polychromatic418967fa.accept_11_8_3_5_1_355 63 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 168 247 (accept_3_3 62 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 168 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 61 168 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 168 247
  (Polychromatic418967fa.accept_16_12_8_7_1_4530 60 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 168 247 (accept_3_3 59 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 168 247 (Polychromatic418967fa.accept_17_7_15_9_1_9019 58 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 168 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 57 168 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 168 247 (accept_3_3 56 168 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 168 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 55 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 168 247
  (Polychromatic418967fa.accept_25_4_18_22_1_14966 54 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 168 247 (accept_3_3 53 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 168 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 52 168 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 168 247 (Polychromatic418967fa.accept_22_7_14_5_1_14965 51 168
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 168 247 (accept_3_3 50 168
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 168 247
  (Polychromatic418967fa.accept_10_9_8_7_1_714 49 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 168 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 48 168 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 168 247 (accept_3_3 47 168 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 168 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 46 168 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 168 247 (Polychromatic418967fa.accept_10_5_8_7_1_2174
  45 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 168 247 (accept_3_3 44
  168 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 168 247
  (Polychromatic418967fa.accept_9_7_6_4_1_483 43 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 168 247 (Polychromatic418967fa.accept_15_12_3_7_1_4123 42 168 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 168 247 (accept_3_3 41 168 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 168 247 (Polychromatic418967fa.accept_15_10_3_7_1_715 40 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 168 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 39 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 168 247 (accept_3_3 38 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 168 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 37 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 168 247 (Polychromatic418967fa.accept_16_4_8_7_1_3396 36 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 168 247 (accept_3_3 35 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 168 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 34 168 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 168 247
  (Polychromatic418967fa.accept_16_1_8_7_1_3377 33 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 168 247 (accept_3_3 32 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 168 247 (Polychromatic418967fa.accept_16_15_8_7_1_3407 31 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 168 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 30 168 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 168 247 (accept_3_3 29 168 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 168 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 28 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 168 247
  (Polychromatic418967fa.accept_15_12_3_7_1_4123 27 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 168 247 (accept_3_3 26 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 168 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 25 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 168 247 (Polychromatic418967fa.accept_17_7_15_9_1_9019 24 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 168 247 (accept_3_3 23 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 168 247 (Polychromatic418967fa.accept_26_22_12_13_1_7468 22
  168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 168 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 21 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 168 247 (accept_3_3 20 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 168 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 19 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 168 247 (Polychromatic418967fa.accept_17_1_15_9_1_1743 18 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 168 247 (accept_3_3 17 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 168 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 16 168 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 168 247
  (Polychromatic418967fa.accept_10_5_8_7_1_2174 15 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 168 247 (accept_3_3 14 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 168 247 (Polychromatic418967fa.accept_22_13_14_5_1_5370 13 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 168 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 12 168 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 168 247 (accept_3_3 11 168 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 168 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 10 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 168 247
  (Polychromatic418967fa.accept_10_9_8_7_1_714 9 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 168 247 (accept_3_3 8 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  168 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 7 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 168 247 (Polychromatic418967fa.accept_17_6_15_9_1_1791 6 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 168 247 (accept_3_3 5 168 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 168 247 (Polychromatic418967fa.accept_15_4_3_7_1_713 4 168 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 168 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 3 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 168 247 (accept_3_3 2 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  168 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 1 168 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 168 247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 81 167 247 (Eq.refl Bool.true) (allA_of_3_1 81 167 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 82 166 247 (Eq.refl Bool.true) (allA_succ_of_accept 81 166 247 (Polychromatic418967fa.accept_4_1_2_3_1_9
  81 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 166 247 (accept_3_3 80
  166 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 166 247
  (Polychromatic418967fa.accept_16_15_6_7_1_4512 79 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 166 247 (Polychromatic418967fa.accept_17_10_13_9_1_3913 78 166 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 166 247 (accept_3_3 77 166 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 166 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 76 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 166 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 75 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 166 247 (accept_3_3 74 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 166 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 166 247 (Polychromatic418967fa.accept_11_6_1_5_1_2388 72 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 166 247 (accept_3_3 71 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 166 247 (Polychromatic418967fa.accept_15_10_1_7_1_5207 70 166
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 166 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 69 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 166 247 (accept_3_3 68 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 166 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 67 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 166 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 66 166 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 166 247 (accept_3_3 65 166 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 166 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 64 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 166 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 63 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 166 247 (accept_3_3 62 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 166 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 166 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 60 166 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 166 247 (accept_3_3 59 166 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 166 247 (Polychromatic418967fa.accept_23_12_5_17_1_14901 58 166 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 166 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 57 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 166 247 (accept_3_3 56 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 166 247 (Polychromatic418967fa.accept_15_10_1_7_1_5207 55 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 166 247 (Polychromatic418967fa.accept_15_9_1_7_1_1350 54 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 166 247 (accept_3_3 53 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 166 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 52 166 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 166 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 51 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 166 247 (accept_3_3 50 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 166 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 166 247 (Polychromatic418967fa.accept_22_4_12_5_1_11851 48 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 166 247 (accept_3_3 47 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 166 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 46 166 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 166 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 45 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 166 247 (accept_3_3 44 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 166 247 (Polychromatic418967fa.accept_10_3_6_7_1_2188 43 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 166 247 (Polychromatic418967fa.accept_25_17_16_22_1_14964 42 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 166 247 (accept_3_3 41 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 166 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 40 166
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 166 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 166 247 (accept_3_3 38 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 166 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 166 247 (Polychromatic418967fa.accept_15_6_1_7_1_4079 36 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 166 247 (accept_3_3 35 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 166 247 (Polychromatic418967fa.accept_21_13_19_16_1_721 34 166
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 166 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 33 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 166 247 (accept_3_3 32 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 166 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 31 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 166 247 (Polychromatic418967fa.accept_26_4_10_13_1_14963 30 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 166 247 (accept_3_3 29 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 166 247 (Polychromatic418967fa.accept_11_6_1_5_1_2388 28 166
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 166 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 166 247 (accept_3_3 26 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 166 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 166 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 24 166 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 166 247 (accept_3_3 23 166 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 166 247 (Polychromatic418967fa.accept_17_5_13_9_1_9018 22 166 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 166 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 166 247 (accept_3_3 20 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 166 247 (Polychromatic418967fa.accept_20_19_6_7_1_9289 19 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 166 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 18 166 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 166 247 (accept_3_3 17 166 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 166 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 16 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 166 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 166 247 (accept_3_3 14 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 166 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 166 247 (Polychromatic418967fa.accept_20_12_6_7_1_7875 12 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 166 247 (accept_3_3 11 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 166 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 10 166 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 166 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 166 247 (accept_3_3 8 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  166 247 (Polychromatic418967fa.accept_14_7_12_9_1_2926 7 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 166 247 (Polychromatic418967fa.accept_11_6_1_5_1_2388 6 166 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 166 247 (accept_3_3 5 166 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 166 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 4 166 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 166 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 166 247 (accept_3_3 2 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  166 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 166 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 166 247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 83 165 247 (Eq.refl Bool.true) (allA_succ_of_accept 82 165 247 (Polychromatic418967fa.accept_4_2_1_3_1_27
  82 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 165 247
  (Polychromatic418967fa.accept_18_9_3_13_1_5905 81 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 165 247 (accept_3_3 80 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 165 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 79 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 165 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 78 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 165 247 (accept_3_3 77 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 165 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 165 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 165 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 75 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 165 247 (accept_3_3 74 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 165 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 73 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 165 247 (Polychromatic418967fa.accept_10_2_5_7_1_1124 72 165 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 165 247 (accept_3_3 71 165 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 165 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 165 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 165 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 69 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 165 247 (accept_3_3 68 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 165 247 (Polychromatic418967fa.accept_23_21_4_17_1_14962 67 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 165 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 165 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 165 247 (accept_3_3 65 165 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 165 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 165 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 165 247
  (Polychromatic418967fa.accept_10_3_5_7_1_330 63 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 165 247 (accept_3_3 62 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 165 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 61 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 165 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 60 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 165 247 (accept_3_3 59 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 165 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 165 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 165 247
  (Polychromatic418967fa.accept_21_15_18_16_1_2942 57 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 165 247 (accept_3_3 56 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 165 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 55 165 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 165 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 165 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 165 247 (accept_3_3 53 165 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 165 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 52
  165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 165 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 51 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 165 247 (accept_3_3 50 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 165 247 (Polychromatic418967fa.accept_20_9_5_7_1_6336 49 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 165 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 48 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 165 247 (accept_3_3 47 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 165 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 165 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 165 247
  (Polychromatic418967fa.accept_18_9_3_13_1_5905 45 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 165 247 (accept_3_3 44 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 165 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 43 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 165 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 165 247 (accept_3_3 41 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 165 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 165 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 165 247
  (Polychromatic418967fa.accept_12_3_9_7_1_472 39 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 165 247 (accept_3_3 38 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 165 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 37 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 165 247 (Polychromatic418967fa.accept_21_15_18_16_1_2942 36 165 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 165 247 (accept_3_3 35 165 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 165 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 165 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 165 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 33 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 165 247 (accept_3_3 32 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 165 247 (Polychromatic418967fa.accept_17_14_12_9_1_2774 31 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 165 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 165 247 (accept_3_3 29 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 165 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 165 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 165 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 27 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 165 247 (accept_3_3 26 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 165 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 25 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 165 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 24 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 165 247 (accept_3_3 23 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 165 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 165 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 165 247
  (Polychromatic418967fa.accept_17_4_12_9_1_6379 21 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 165 247 (accept_3_3 20 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 165 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 19 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 165 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 165 247 (accept_3_3 17 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 165 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 165 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 165 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 15 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 165 247 (accept_3_3 14 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 165 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 13 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 165 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 12 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 165 247 (accept_3_3 11 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 165 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 165 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 165 247
  (Polychromatic418967fa.accept_18_9_3_13_1_5905 9 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 165 247 (accept_3_3 8 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  165 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 7 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 165 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 165 247 (accept_3_3 5 165 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 165 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 165 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 165 247
  (Polychromatic418967fa.accept_10_3_5_7_1_330 3 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 165 247 (accept_3_3 2 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  165 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 1 165 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 165 247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 84 164 247 (Eq.refl Bool.true) (allA_of_3_1 84 164 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 85 163 247 (Eq.refl Bool.true) (allA_succ_of_accept 84 163 247 (Polychromatic418967fa.accept_8_4_3_7_1_491
  84 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 163 247 (accept_3_3 83
  163 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 163 247
  (Polychromatic418967fa.accept_18_10_1_13_1_2192 82 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 163 247 (Polychromatic418967fa.accept_15_6_13_7_1_222 81 163 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 163 247 (accept_3_3 80 163 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 163 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 79 163 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 163 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 78 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 163 247 (accept_3_3 77 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 163 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 76 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 163 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 75 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 163 247 (accept_3_3 74 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 163 247 (Polychromatic418967fa.accept_11_7_9_5_1_338 73 163 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 163 247
  (Polychromatic418967fa.accept_26_20_7_13_1_14961 72 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 163 247 (accept_3_3 71 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 163 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 70 163 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 163 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 69 163 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 163 247 (accept_3_3 68 163 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 163 247
  (Polychromatic418967fa.accept_17_16_10_9_1_11361 67 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 163 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 66 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 163 247 (accept_3_3 65 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 163 247 (Polychromatic418967fa.accept_10_4_3_7_1_1110 64 163 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 163 247
  (Polychromatic418967fa.accept_16_15_3_7_1_3389 63 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 163 247 (accept_3_3 62 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 163 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 61 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 163 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 60 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 163 247 (accept_3_3 59 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 163 247 (Polychromatic418967fa.accept_16_10_3_7_1_8094 58 163 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 163 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 57 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 163 247 (accept_3_3 56 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 163 247 (Polychromatic418967fa.accept_10_5_3_7_1_1108 55 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 163 247 (Polychromatic418967fa.accept_10_4_3_7_1_1110 54 163 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 163 247 (accept_3_3 53 163 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 163 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 52 163 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 163 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 51 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 163 247 (accept_3_3 50 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 163 247 (Polychromatic418967fa.accept_24_1_19_7_1_6281 49 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 163 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 48 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 163 247 (accept_3_3 47 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 163 247 (Polychromatic418967fa.accept_10_6_3_7_1_2197 46 163 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 163 247
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 45 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 163 247 (accept_3_3 44 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 163 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 43 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 163 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 42 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 163 247 (accept_3_3 41 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 163 247 (Polychromatic418967fa.accept_11_7_9_5_1_338 40 163 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 163 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 39 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 163 247 (accept_3_3 38 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 163 247 (Polychromatic418967fa.accept_17_3_10_9_1_8970 37 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 163 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 36 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 163 247 (accept_3_3 35 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 163 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 34 163 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 163 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 33 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 163 247 (accept_3_3 32 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 163 247 (Polychromatic418967fa.accept_16_15_3_7_1_3389 31 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 163 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 30 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 163 247 (accept_3_3 29 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 163 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 28 163 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 163 247
  (Polychromatic418967fa.accept_16_11_3_7_1_2375 27 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 163 247 (accept_3_3 26 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 163 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 25 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 163 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 24 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 163 247 (accept_3_3 23 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 163 247 (Polychromatic418967fa.accept_24_22_19_7_1_14842 22 163 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 163 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 21 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 163 247 (accept_3_3 20 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 163 247 (Polychromatic418967fa.accept_23_19_2_17_1_1954 19 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 163 247 (Polychromatic418967fa.accept_11_7_9_5_1_338 18 163 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 163 247 (accept_3_3 17 163 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 163 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 16 163 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 163 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 15 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 163 247 (accept_3_3 14 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 163 247 (Polychromatic418967fa.accept_17_13_10_9_1_946 13 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 163 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 12 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 163 247 (accept_3_3 11 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 163 247 (Polychromatic418967fa.accept_16_10_3_7_1_8094 10 163 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 163 247
  (Polychromatic418967fa.accept_15_9_13_7_1_1361 9 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 163 247 (accept_3_3 8 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  163 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 7 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 163 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 6 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 163 247 (accept_3_3 5 163 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 163 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 4 163 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 163 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 3 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 163 247 (accept_3_3 2 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  163 247 (Polychromatic418967fa.accept_17_1_10_9_1_3884 1 163 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 163 247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 86 162 247 (Eq.refl Bool.true) (allA_succ_of_accept 85 162 247 (Polychromatic418967fa.accept_4_1_2_3_1_9
  85 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 162 247
  (Polychromatic418967fa.accept_10_4_2_7_1_373 84 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 162 247 (accept_3_3 83 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 162 247 (Polychromatic418967fa.accept_24_10_18_7_1_2928 82 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 162 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 81 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 162 247 (accept_3_3 80 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 162 247 (Polychromatic418967fa.accept_10_9_2_7_1_1096 79 162 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 162 247
  (Polychromatic418967fa.accept_15_3_12_7_1_1346 78 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 162 247 (accept_3_3 77 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 162 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 76 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 162 247 (Polychromatic418967fa.accept_10_5_2_7_1_345 75 162 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 162 247 (accept_3_3 74 162 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 162 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 162 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 162 247
  (Polychromatic418967fa.accept_20_12_2_7_1_4788 72 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 162 247 (accept_3_3 71 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 162 247 (Polychromatic418967fa.accept_15_10_12_7_1_1358 70 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 162 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 162 247 (accept_3_3 68 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 162 247 (Polychromatic418967fa.accept_25_17_12_22_1_14960 67 162 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 162 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 66 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 162 247 (accept_3_3 65 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 162 247 (Polychromatic418967fa.accept_10_4_2_7_1_373 64 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 162 247 (Polychromatic418967fa.accept_15_3_12_7_1_1346 63 162 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 162 247 (accept_3_3 62 162 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 162 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 162 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 162 247
  (Polychromatic418967fa.accept_16_12_2_7_1_6853 60 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 162 247 (accept_3_3 59 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 162 247 (Polychromatic418967fa.accept_11_3_8_5_1_336 58 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 162 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 162 247 (accept_3_3 56 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 162 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 55 162 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 162 247
  (Polychromatic418967fa.accept_10_4_2_7_1_373 54 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 162 247 (accept_3_3 53 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 162 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 52 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 162 247 (Polychromatic418967fa.accept_15_6_12_7_1_1360 51 162 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 162 247 (accept_3_3 50 162 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 162 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 162 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 162 247
  (Polychromatic418967fa.accept_7_6_1_2_1_230 48 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 162 247 (accept_3_3 47 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 162 247 (Polychromatic418967fa.accept_11_2_8_5_1_1219 46 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 162 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 162 247 (accept_3_3 44 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 162 247 (Polychromatic418967fa.accept_14_1_8_9_1_1312 43 162 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 162 247
  (Polychromatic418967fa.accept_25_17_12_22_1_14960 42 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 162 247 (accept_3_3 41 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 162 247 (Polychromatic418967fa.accept_15_10_12_7_1_1358 40 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 162 247 (Polychromatic418967fa.accept_10_9_2_7_1_1096
  39 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 162 247 (accept_3_3 38
  162 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 162 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 37 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 162 247 (Polychromatic418967fa.accept_11_3_8_5_1_336 36 162 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 162 247 (accept_3_3 35 162 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 162 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 34 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 162 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 33
  162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 162 247 (accept_3_3 32
  162 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 162 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 31 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 162 247 (Polychromatic418967fa.accept_21_9_15_16_1_4328 30 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 162 247 (accept_3_3 29 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 162 247 (Polychromatic418967fa.accept_16_12_2_7_1_6853 28 162 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 162 247
  (Polychromatic418967fa.accept_7_6_1_2_1_230 27 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 162 247 (accept_3_3 26 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 162 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 162 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 24 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 162 247 (accept_3_3 23 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 162 247 (Polychromatic418967fa.accept_21_1_15_16_1_5891 22 162 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 162 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 162 247 (accept_3_3 20 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 162 247 (Polychromatic418967fa.accept_10_9_2_7_1_1096 19 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 162 247 (Polychromatic418967fa.accept_15_3_12_7_1_1346 18 162 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 162 247 (accept_3_3 17 162 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 162 247 (Polychromatic418967fa.accept_23_16_1_17_1_14959 16
  162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 162 247
  (Polychromatic418967fa.accept_10_5_2_7_1_345 15 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 162 247 (accept_3_3 14 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 162 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 162 247 (Polychromatic418967fa.accept_16_12_2_7_1_6853 12 162 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 162 247 (accept_3_3 11 162 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 162 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 10 162 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 162 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 162 247 (accept_3_3 8 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  162 247 (Polychromatic418967fa.accept_23_7_1_17_1_14958 7 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 162 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 6 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 162 247 (accept_3_3 5 162 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 162 247 (Polychromatic418967fa.accept_10_4_2_7_1_373 4 162 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 162 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 3 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 162 247 (accept_3_3 2 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  162 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 162 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 162 247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 87 161 247 (Eq.refl Bool.true) (allA_of_3_1 87 161 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 88 160 247 (Eq.refl Bool.true) (allA_succ_of_accept 87 160 247 (Polychromatic418967fa.accept_6_3_4_1_1_8
  87 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 160 247 (accept_3_3 86
  160 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 160 247
  (Polychromatic418967fa.accept_7_1_6_2_1_18 85 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 160 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 84 160 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 160 247 (accept_3_3 83 160 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 160 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 82 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 160 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 81
  160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 160 247 (accept_3_3 80
  160 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 160 247
  (Polychromatic418967fa.accept_15_4_10_7_1_1356 79 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 160 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 78 160 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 160 247 (accept_3_3 77 160 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 160 247 (Polychromatic418967fa.accept_11_10_6_5_1_1239 76 160 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 160 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 75 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 160 247 (accept_3_3 74 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 160 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 73 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 160 247 (Polychromatic418967fa.accept_15_12_10_7_1_1357 72 160 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 160 247 (accept_3_3 71 160 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 160 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 70 160
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 160 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 69 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 160 247 (accept_3_3 68 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 160 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 67 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 160 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 66 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 160 247 (accept_3_3 65 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 160 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 64 160 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 160 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 63 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 160 247 (accept_3_3 62 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 160 247 (Polychromatic418967fa.accept_15_1_10_7_1_4087 61 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 160 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 60 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 160 247 (accept_3_3 59 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 160 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 58 160 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 160 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 160 247 (accept_3_3 56 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 160 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 55 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 160 247 (Polychromatic418967fa.accept_11_10_6_5_1_1239 54 160 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 160 247 (accept_3_3 53 160 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 160 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 52 160 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 160 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 51 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 160 247 (accept_3_3 50 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 160 247 (Polychromatic418967fa.accept_15_4_10_7_1_1356 49 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 160 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 48 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 160 247 (accept_3_3 47 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 160 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 46 160 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 160 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 160 247 (accept_3_3 44 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 160 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 43 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 160 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 42 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 160 247 (accept_3_3 41 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 160 247 (Polychromatic418967fa.accept_21_19_13_16_1_7317 40 160 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 160 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 160 247 (accept_3_3 38 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 160 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 37 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 160 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 36 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 160 247 (accept_3_3 35 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 160 247 (Polychromatic418967fa.accept_11_1_6_5_1_1732 34 160 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 160 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 160 247 (accept_3_3 32 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 160 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 31 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 160 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 30 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 160 247 (accept_3_3 29 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 160 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 28 160 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 160 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 160 247 (accept_3_3 26 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 160 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 25 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 160 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 24 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 160 247 (accept_3_3 23 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 160 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 22 160 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 160 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 160 247 (accept_3_3 20 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 160 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 19 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 160 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 18 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 160 247 (accept_3_3 17 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 160 247 (Polychromatic418967fa.accept_15_1_10_7_1_4087 16 160 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 160 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 160 247 (accept_3_3 14 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 160 247 (Polychromatic418967fa.accept_24_13_16_7_1_1542 13 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 160 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 12 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 160 247 (accept_3_3 11 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 160 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 10 160 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 160 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 160 247 (accept_3_3 8 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  160 247 (Polychromatic418967fa.accept_21_7_13_16_1_9068 7 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 160 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 6 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 160 247 (accept_3_3 5 160 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 160 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 4 160 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 160 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 160 247 (accept_3_3 2 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  160 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 1 160 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 160 247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 89 159 247 (Eq.refl Bool.true) (allA_succ_of_accept 88 159 247 (Polychromatic418967fa.accept_6_4_3_1_1_57
  88 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 159 247
  (Polychromatic418967fa.accept_7_3_5_2_1_17 87 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 159 247 (accept_3_3 86 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 159 247 (Polychromatic418967fa.accept_24_13_15_7_1_13263 85 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 159 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 84 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 159 247 (accept_3_3 83 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 159 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 82 159 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 159 247
  (Polychromatic418967fa.accept_7_4_5_2_1_243 81 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 159 247 (accept_3_3 80 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 159 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 79 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 159 247 (Polychromatic418967fa.accept_10_8_9_7_1_1118 78 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 159 247 (accept_3_3 77 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 159 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 159 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 159 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 75 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 159 247 (accept_3_3 74 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 159 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 73 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 159 247 (Polychromatic418967fa.accept_10_2_9_7_1_720 72 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 159 247 (accept_3_3 71 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 159 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 70 159 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 159 247
  (Polychromatic418967fa.accept_12_9_3_7_1_924 69 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 159 247 (accept_3_3 68 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 159 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 67 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 159 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 66 159 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 159 247 (accept_3_3 65 159 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 159 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 159 247
  (Polychromatic418967fa.accept_14_7_5_9_1_2911 63 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 159 247 (accept_3_3 62 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 159 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 61 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 159 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 60 159 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 159 247 (accept_3_3 59 159 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 159 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 159 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 57 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 159 247 (accept_3_3 56 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 159 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 55 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 159 247 (Polychromatic418967fa.accept_16_6_15_7_1_1510 54 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 159 247 (accept_3_3 53 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 159 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 159 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 159 247
  (Polychromatic418967fa.accept_16_3_15_7_1_3417 51 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 159 247 (accept_3_3 50 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 159 247 (Polychromatic418967fa.accept_14_7_5_9_1_2911 49 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 159 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 48 159 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 159 247 (accept_3_3 47 159 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 159 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 159 247
  (Polychromatic418967fa.accept_7_3_5_2_1_17 45 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 159 247 (accept_3_3 44 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 159 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 43 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 159 247 (Polychromatic418967fa.accept_10_2_9_7_1_720 42 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 159 247 (accept_3_3 41 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 159 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 159 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 159 247
  (Polychromatic418967fa.accept_7_4_5_2_1_243 39 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 159 247 (accept_3_3 38 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 159 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 37 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 159 247 (Polychromatic418967fa.accept_26_10_3_13_1_14957 36 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 159 247 (accept_3_3 35 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 159 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 159 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 159 247
  (Polychromatic418967fa.accept_12_9_3_7_1_924 33 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 159 247 (accept_3_3 32 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 159 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 31 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 159 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 30 159 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 159 247 (accept_3_3 29 159 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 159 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 159 247
  (Polychromatic418967fa.accept_16_11_15_7_1_5654 27 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 159 247 (accept_3_3 26 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 159 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 25 159 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 159 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 24 159 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 159 247 (accept_3_3 23 159 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 159 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 22
  159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 159 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 21 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 159 247 (accept_3_3 20 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 159 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 19 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 159 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 18 159 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 159 247 (accept_3_3 17 159 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 159 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 159 247
  (Polychromatic418967fa.accept_17_15_6_9_1_13743 15 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 159 247 (accept_3_3 14 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 159 247 (Polychromatic418967fa.accept_15_13_9_7_1_2194 13 159 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 159 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 12 159 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 159 247 (accept_3_3 11 159 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 159 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 10
  159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 159 247
  (Polychromatic418967fa.accept_12_9_3_7_1_924 9 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 159 247 (accept_3_3 8 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  159 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 7 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 159 247 (Polychromatic418967fa.accept_16_6_15_7_1_1510 6 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 159 247 (accept_3_3 5 159 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 159 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 159 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 159 247
  (Polychromatic418967fa.accept_7_3_5_2_1_17 3 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 159 247 (accept_3_3 2 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  159 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 1 159 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 159 247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 90 158 247 (Eq.refl Bool.true) (allA_of_3_1 90 158 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 91 157 247 (Eq.refl Bool.true) (allA_succ_of_accept 90 157 247 (Polychromatic418967fa.accept_4_2_1_3_1_27
  90 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 157 247 (accept_3_3 89
  157 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 157 247
  (Polychromatic418967fa.accept_20_8_17_7_1_12099 88 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 157 247 (Polychromatic418967fa.accept_17_2_4_9_1_2791 87 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 157 247 (accept_3_3 86 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 157 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 85 157 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 157 247
  (Polychromatic418967fa.accept_16_4_13_7_1_4522 84 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 157 247 (accept_3_3 83 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 157 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 82 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 157 247 (Polychromatic418967fa.accept_17_13_4_9_1_6390 81 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 157 247 (accept_3_3 80 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 157 247 (Polychromatic418967fa.accept_20_19_17_7_1_6299 79 157
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 157 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 78 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 157 247 (accept_3_3 77 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 157 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 76 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 157 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 75 157 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 157 247 (accept_3_3 74 157 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 157 247 (Polychromatic418967fa.accept_16_9_13_7_1_1509 73 157 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 157 247
  (Polychromatic418967fa.accept_20_12_17_7_1_4786 72 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 157 247 (accept_3_3 71 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 157 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 157 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 157 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 69 157 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 157 247 (accept_3_3 68 157 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 157 247
  (Polychromatic418967fa.accept_21_4_10_16_1_13516 67 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 157 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 157 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 157 247 (accept_3_3 65 157 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 157 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 64 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 157 247
  (Polychromatic418967fa.accept_11_8_3_5_1_355 63 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 157 247 (accept_3_3 62 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 157 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 61 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 157 247 (Polychromatic418967fa.accept_22_16_3_5_1_14956 60 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 157 247 (accept_3_3 59 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 157 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 157 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 157 247
  (Polychromatic418967fa.accept_7_1_3_2_1_13 57 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 157 247 (accept_3_3 56 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 157 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 55 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 157 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 157 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 157 247 (accept_3_3 53 157 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 157 247 (Polychromatic418967fa.accept_11_8_3_5_1_355 52 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 157 247
  (Polychromatic418967fa.accept_21_9_10_16_1_7327 51 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 157 247 (accept_3_3 50 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 157 247 (Polychromatic418967fa.accept_20_9_17_7_1_4748 49 157 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 157 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 48 157 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 157 247 (accept_3_3 47 157 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 157 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 46
  157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 157 247
  (Polychromatic418967fa.accept_21_3_10_16_1_4340 45 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 157 247 (accept_3_3 44 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 157 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 43 157 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 157 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 157 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 157 247 (accept_3_3 41 157 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 157 247 (Polychromatic418967fa.accept_7_5_3_2_1_249
  40 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 157 247
  (Polychromatic418967fa.accept_20_19_17_7_1_6299 39 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 157 247 (accept_3_3 38 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 157 247 (Polychromatic418967fa.accept_22_15_3_5_1_14930 37 157 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 157 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 36
  157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 157 247 (accept_3_3 35
  157 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 157 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 34 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 157 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 33 157 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 157 247 (accept_3_3 32 157 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 157 247 (Polychromatic418967fa.accept_17_14_4_9_1_2792 31 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 157 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 30 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 157 247 (accept_3_3 29 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 157 247 (Polychromatic418967fa.accept_20_8_17_7_1_12099 28 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 157 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 27 157 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 157 247 (accept_3_3 26 157 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 157 247 (Polychromatic418967fa.accept_16_9_13_7_1_1509 25 157 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 157 247
  (Polychromatic418967fa.accept_20_4_17_7_1_3393 24 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 157 247 (accept_3_3 23 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 157 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 157 247 (Polychromatic418967fa.accept_23_21_19_17_1_11738 21 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 157 247 (accept_3_3 20 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 157 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 19 157 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 157 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 18 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 157 247 (accept_3_3 17 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 157 247 (Polychromatic418967fa.accept_20_16_17_7_1_7845 16 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 157 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 15 157 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 157 247 (accept_3_3 14 157 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 157 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 13 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 157 247
  (Polychromatic418967fa.accept_7_5_3_2_1_249 12 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 157 247 (accept_3_3 11 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 157 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 157 247 (Polychromatic418967fa.accept_16_9_13_7_1_1509 9 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 157 247 (accept_3_3 8 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 157 247 (Polychromatic418967fa.accept_21_7_10_16_1_4338 7 157
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 157 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 157 247 (accept_3_3 5 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  157 247 (Polychromatic418967fa.accept_16_4_13_7_1_4522 4 157 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 157 247 (Polychromatic418967fa.accept_21_3_10_16_1_4340 3 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 157 247 (accept_3_3 2 157 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 157 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 1 157 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 157
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 92 156 247
  (Eq.refl Bool.true) (allA_succ_of_gcd 91 156 247 13 7 12 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 90 156 247 (Polychromatic418967fa.accept_21_6_9_16_1_2939 90 156
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 156 247 (accept_3_3 89 156
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 156 247
  (Polychromatic418967fa.accept_9_7_3_4_1_218 88 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 87 156 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 87 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 156 247 (accept_3_3 86 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 85 156 247 (Polychromatic418967fa.accept_11_8_2_5_1_1769 85 156 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 156 247
  (Polychromatic418967fa.accept_16_4_12_7_1_4475 84 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 156 247 (accept_3_3 83 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 156 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 82 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 156 247 (Polychromatic418967fa.accept_10_1_6_7_1_710 81 156 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 156 247 (accept_3_3 80 156 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 156 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 79 156 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 156 247 13 6 12 19 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 156 247 (accept_3_3 77
  156 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 156 247
  (Polychromatic418967fa.accept_15_1_6_7_1_6282 76 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 156 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 75 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 156 247 (accept_3_3 74 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 156 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 73 156 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 156 247
  (Polychromatic418967fa.accept_15_12_6_7_1_1353 72 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 156 247 (accept_3_3 71 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 156 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 70 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 156 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 69 156 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 156 247 (accept_3_3 68 156 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 156 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 67 156 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 156 247
  (Polychromatic418967fa.accept_16_2_12_7_1_3410 66 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 65 156 247 13 5 12 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 64 156 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 64 156 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 156 247 (Polychromatic418967fa.accept_10_3_6_7_1_2188
  63 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 156 247 (accept_3_3 62
  156 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 156 247
  (Polychromatic418967fa.accept_9_7_3_4_1_218 61 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 156 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 60 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 156 247 (accept_3_3 59 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 156 247 (Polychromatic418967fa.accept_15_13_6_7_1_1369 58 156 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 156 247
  (Polychromatic418967fa.accept_15_12_6_7_1_1353 57 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 156 247 (accept_3_3 56 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 156 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 55 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 156 247 (Polychromatic418967fa.accept_21_12_9_16_1_11973 54 156 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 156 247 (accept_3_3 53 156 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 156 247 13 4 12 19 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 156 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 51
  156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 156 247 (accept_3_3 50
  156 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 156 247
  (Polychromatic418967fa.accept_14_7_2_9_1_2093 49 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 156 247 (Polychromatic418967fa.accept_21_6_9_16_1_2939 48 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 156 247 (accept_3_3 47 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 156 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 46 156 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 156 247
  (Polychromatic418967fa.accept_17_11_3_9_1_6387 45 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 156 247 (accept_3_3 44 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 156 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 43 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 156 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 42 156 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 156 247 (accept_3_3 41 156 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 156 247 (Polychromatic418967fa.accept_16_8_12_7_1_2399 40 156 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 156 247 13 3 12 19 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 156 247 (accept_3_3 38
  156 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 156 247
  (Polychromatic418967fa.accept_9_1_3_4_1_47 37 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 156 247 (Polychromatic418967fa.accept_16_4_12_7_1_4475 36 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 156 247 (accept_3_3 35 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 156 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 34 156 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 156 247 (Polychromatic418967fa.accept_9_6_3_4_1_477
  33 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 156 247 (accept_3_3 32
  156 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 156 247
  (Polychromatic418967fa.accept_10_1_6_7_1_710 31 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 156 247 (Polychromatic418967fa.accept_11_8_2_5_1_1769 30 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 156 247 (accept_3_3 29 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 156 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 28 156 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 156 247 (Polychromatic418967fa.accept_8_3_4_7_1_475
  27 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 156 247 13 2 12 19
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 156 247
  (Polychromatic418967fa.accept_9_7_3_4_1_218 25 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 156 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 24 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 156 247 (accept_3_3 23 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 156 247 (Polychromatic418967fa.accept_23_22_18_17_1_14955 22 156 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 156 247
  (Polychromatic418967fa.accept_10_1_6_7_1_710 21 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 156 247 (accept_3_3 20 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 156 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 19 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 156 247 (Polychromatic418967fa.accept_14_4_2_9_1_2092 18 156 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 156 247 (accept_3_3 17 156 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 156 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 16 156 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 156 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 15 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 156 247 (accept_3_3 14 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 13
  156 247 13 1 12 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 12 156 247 (Polychromatic418967fa.accept_15_12_6_7_1_1353 12 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 156 247 (accept_3_3 11 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 156 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 10 156 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 156 247 (Polychromatic418967fa.accept_20_9_16_7_1_1129
  9 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 156 247 (accept_3_3 8
  156 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 156 247
  (Polychromatic418967fa.accept_9_7_3_4_1_218 7 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 156 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 6 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 156 247 (accept_3_3 5 156 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 156 247 (Polychromatic418967fa.accept_14_4_2_9_1_2092 4 156 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 156 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 3
  156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 156 247 (accept_3_3 2 156
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 156 247 (Polychromatic418967fa.accept_9_1_3_4_1_47
  1 156 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 156
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 93 155 247
  (Eq.refl Bool.true) (allA_of_3_1 93 155 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 94 154 247 (Eq.refl
  Bool.true) (allA_succ_of_accept 93 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 93 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 154 247 (accept_3_3 92 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 154 247 (Polychromatic418967fa.accept_10_1_4_7_1_374 91 154 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 154 247
  (Polychromatic418967fa.accept_21_6_7_16_1_9035 90 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 154 247 (accept_3_3 89 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 154 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 88 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 154 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 87 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 154 247 (accept_3_3 86 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 85 154 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 154 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 84 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 154 247 (accept_3_3 83 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 154 247 (Polychromatic418967fa.accept_10_2_4_7_1_352 82 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 81 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 154 247 (accept_3_3 80 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 154 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 79 154 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 154 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 78 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 154 247 (accept_3_3 77 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 154 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 76 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 154 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 75 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 154 247 (accept_3_3 74 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 154 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 154 247
  (Polychromatic418967fa.accept_10_2_4_7_1_352 72 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 154 247 (accept_3_3 71 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 154 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 70 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 154 247 (accept_3_3 68 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 154 247 (Polychromatic418967fa.accept_16_3_10_7_1_4518 67 154 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 154 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 66 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 154 247 (accept_3_3 65 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 154 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 64 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 154 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 63 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 154 247 (accept_3_3 62 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 154 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 154 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 60 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 154 247 (accept_3_3 59 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 154 247 (Polychromatic418967fa.accept_18_4_10_13_1_5883 58 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 154 247 (accept_3_3 56 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 154 247 (Polychromatic418967fa.accept_15_10_4_7_1_3127 55 154 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 154 247
  (Polychromatic418967fa.accept_17_3_1_9_1_9012 54 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 154 247 (accept_3_3 53 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 154 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 52 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 154 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 51 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 154 247 (accept_3_3 50 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 154 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 154 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 48 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 154 247 (accept_3_3 47 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 154 247 (Polychromatic418967fa.accept_16_14_10_7_1_2363 46 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 154 247 (accept_3_3 44 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 154 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 43 154 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 154 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 42 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 154 247 (accept_3_3 41 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 154 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 40 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 154 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 39 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 154 247 (accept_3_3 38 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 154 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 154 247
  (Polychromatic418967fa.accept_27_9_19_4_1_7133 36 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 154 247 (accept_3_3 35 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 154 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 34 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 154 247 (accept_3_3 32 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 154 247 (Polychromatic418967fa.accept_10_1_4_7_1_374 31 154 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 154 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 30 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 154 247 (accept_3_3 29 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 154 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 28 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 154 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 27 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 154 247 (accept_3_3 26 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 154 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 154 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 24 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 154 247 (accept_3_3 23 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 154 247 (Polychromatic418967fa.accept_10_2_4_7_1_352 22 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 154 247 (accept_3_3 20 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 154 247 (Polychromatic418967fa.accept_16_3_10_7_1_4518 19 154 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 154 247
  (Polychromatic418967fa.accept_15_3_4_7_1_1352 18 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 154 247 (accept_3_3 17 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 154 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 16 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 154 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 15 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 154 247 (accept_3_3 14 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 154 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 154 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 12 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 154 247 (accept_3_3 11 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 154 247 (Polychromatic418967fa.accept_15_10_4_7_1_3127 10 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 154 247 (accept_3_3 8 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 154 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 7 154 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 154 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 6 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 154 247 (accept_3_3 5 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  154 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 4 154 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 154 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 3 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 154 247 (accept_3_3 2 154 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 154 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 154 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 154
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 95 153
  247 (Eq.refl Bool.true) (allA_succ_of_accept 94 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 94 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 153 247
  (Polychromatic418967fa.accept_16_13_9_7_1_4532 93 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 153 247 (accept_3_3 92 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 153 247 (Polychromatic418967fa.accept_21_7_6_16_1_5834 91 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 90 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 153 247 (accept_3_3 89 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 153 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 153 247
  (Polychromatic418967fa.accept_7_3_6_2_1_90 87 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 153 247 (accept_3_3 86 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 153 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 85 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 153 247 (Polychromatic418967fa.accept_10_4_3_7_1_1110 84 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 153 247 (accept_3_3 83 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 82 153 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 153 247
  (Polychromatic418967fa.accept_7_4_6_2_1_451 81 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 153 247 (accept_3_3 80 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 153 247 (Polychromatic418967fa.accept_15_4_3_7_1_713 79 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 78 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 153 247 (accept_3_3 77 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 153 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 153 247
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 75 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 153 247 (accept_3_3 74 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 153 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 73 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 153 247 (Polychromatic418967fa.accept_11_6_10_5_1_341 72 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 153 247 (accept_3_3 71 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 153 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 153 247
  (Polychromatic418967fa.accept_25_19_3_22_1_14954 69 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 153 247 (accept_3_3 68 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 153 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 67 153 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 153 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 153 247 (accept_3_3 65 153 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 153 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 64
  153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 153 247
  (Polychromatic418967fa.accept_12_3_9_7_1_472 63 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 153 247 (accept_3_3 62 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 153 247 (Polychromatic418967fa.accept_11_6_10_5_1_341 61 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 153 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 60 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 153 247 (accept_3_3 59 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 153 247
  (Polychromatic418967fa.accept_7_1_6_2_1_18 57 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 153 247 (accept_3_3 56 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 153 247 (Polychromatic418967fa.accept_10_5_3_7_1_1108 55 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 153 247 (accept_3_3 53 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 153 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 153 247
  (Polychromatic418967fa.accept_12_3_9_7_1_472 51 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 153 247 (accept_3_3 50 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 153 247 (Polychromatic418967fa.accept_15_4_3_7_1_713 49 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 153 247 (Polychromatic418967fa.accept_11_4_10_5_1_1202 48 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 153 247 (accept_3_3 47 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 153 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 153 247
  (Polychromatic418967fa.accept_7_3_6_2_1_90 45 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 153 247 (accept_3_3 44 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 153 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 43 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 153 247 (accept_3_3 41 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 153 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 153 247
  (Polychromatic418967fa.accept_7_4_6_2_1_451 39 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 153 247 (accept_3_3 38 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 153 247 (Polychromatic418967fa.accept_11_4_10_5_1_1202 37 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 153 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 36 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 153 247 (accept_3_3 35 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 153 247
  (Polychromatic418967fa.accept_21_12_6_16_1_5855 33 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 153 247 (accept_3_3 32 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 153 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 31 153 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 153 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 153 247 (accept_3_3 29 153 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 153 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28
  153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 153 247
  (Polychromatic418967fa.accept_12_3_9_7_1_472 27 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 153 247 (accept_3_3 26 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 153 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 25 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 153 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 24 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 153 247 (accept_3_3 23 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 153 247
  (Polychromatic418967fa.accept_18_3_9_13_1_1235 21 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 153 247 (accept_3_3 20 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 153 247 (Polychromatic418967fa.accept_15_4_3_7_1_713 19 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 153 247 (accept_3_3 17 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 153 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 153 247
  (Polychromatic418967fa.accept_7_1_6_2_1_18 15 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 153 247 (accept_3_3 14 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 153 247 (Polychromatic418967fa.accept_16_13_9_7_1_4532 13 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 153 247 (Polychromatic418967fa.accept_15_12_3_7_1_4123 12 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 153 247 (accept_3_3 11 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 153 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 153 247
  (Polychromatic418967fa.accept_21_9_6_16_1_5857 9 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 153 247 (accept_3_3 8 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  153 247 (Polychromatic418967fa.accept_21_7_6_16_1_5834 7 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 153 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 153 247 (accept_3_3 5 153 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 153 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 153 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 153 247
  (Polychromatic418967fa.accept_7_3_6_2_1_90 3 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 153 247 (accept_3_3 2 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  153 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 1 153 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 153
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 96 152
  247 (Eq.refl Bool.true) (allA_of_3_1 96 152 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 97 151 247
  (Eq.refl Bool.true) (allA_succ_of_accept 96 151 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 96 151 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 151 247 (accept_3_3 95 151 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 151 247 (Polychromatic418967fa.accept_10_4_1_7_1_371 94 151
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 151 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 93 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 151 247 (accept_3_3 92 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 151 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 91 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 151 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 90 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 151 247 (accept_3_3 89 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 151 247 (Polychromatic418967fa.accept_23_19_13_17_1_14953 88 151 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 151 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 87 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 151 247 (accept_3_3 86 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 151 247 (Polychromatic418967fa.accept_15_10_1_7_1_5207 85 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 151 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 84 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 151 247 (accept_3_3 83 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 151 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 82 151 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 151 247
  (Polychromatic418967fa.accept_15_6_1_7_1_4079 81 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 151 247 (accept_3_3 80 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 151 247 (Polychromatic418967fa.accept_11_2_8_5_1_1219 79 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 151 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 78 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 151 247 (accept_3_3 77 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 151 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 76 151 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 151 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 75 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 151 247 (accept_3_3 74 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 151 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 73 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 151 247 (Polychromatic418967fa.accept_14_2_11_9_1_2925 72 151 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 151 247 (accept_3_3 71 151 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 151 247 (Polychromatic418967fa.accept_15_10_1_7_1_5207 70 151
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 151 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 69 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 151 247 (accept_3_3 68 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 151 247 (Polychromatic418967fa.accept_26_15_21_13_1_14952 67 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 151 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 66 151 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 151 247 (accept_3_3 65 151 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 151 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 64 151 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 151 247
  (Polychromatic418967fa.accept_26_11_21_13_1_14951 63 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 151 247 (accept_3_3 62 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 151 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 61 151 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 151 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 60 151 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 151 247 (accept_3_3 59 151 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 151 247 (Polychromatic418967fa.accept_11_3_8_5_1_336
  58 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 151 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 57 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 151 247 (accept_3_3 56 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 151 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 55 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 151 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 54 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 151 247 (accept_3_3 53 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 151 247 (Polychromatic418967fa.accept_17_1_15_9_1_1743 52 151 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 151 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 51 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 151 247 (accept_3_3 50 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 151 247 (Polychromatic418967fa.accept_21_7_4_16_1_5888 49 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 151 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 48 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 151 247 (accept_3_3 47 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 151 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 46 151 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 151 247
  (Polychromatic418967fa.accept_26_19_21_13_1_13142 45 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 151 247 (accept_3_3 44 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 151 247 (Polychromatic418967fa.accept_29_14_6_15_1_14950 43 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 151 247 (Polychromatic418967fa.accept_9_6_7_4_1_212
  42 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 151 247 (accept_3_3 41
  151 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 151 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 40 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 151 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 39 151 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 151 247 (accept_3_3 38 151 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 151 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 37 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 151 247 (Polychromatic418967fa.accept_10_6_1_7_1_342
  36 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 151 247 (accept_3_3 35
  151 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 151 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 34 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 151 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 33 151 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 151 247 (accept_3_3 32 151 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 151 247 (Polychromatic418967fa.accept_21_10_4_16_1_9079 31 151 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 151 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 30 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 151 247 (accept_3_3 29 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 151 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 28 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 151 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 27 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 151 247 (accept_3_3 26 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 151 247 (Polychromatic418967fa.accept_11_3_8_5_1_336 25 151 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 151 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 24 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 151 247 (accept_3_3 23 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 151 247 (Polychromatic418967fa.accept_18_4_7_13_1_3303 22 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 151 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 21 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 151 247 (accept_3_3 20 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 151 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 19 151 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 151 247
  (Polychromatic418967fa.accept_17_1_15_9_1_1743 18 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 151 247 (accept_3_3 17 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 151 247 (Polychromatic418967fa.accept_10_6_1_7_1_342 16 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 151 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 15 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 151 247 (accept_3_3 14 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 151 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 13 151 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 151 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 12 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 151 247 (accept_3_3 11 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 151 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 10 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 151 247 (Polychromatic418967fa.accept_15_9_1_7_1_1350 9 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 151 247 (accept_3_3 8 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 151 247 (Polychromatic418967fa.accept_17_7_15_9_1_9019 7 151 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 151 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 6 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 151 247 (accept_3_3 5 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  151 247 (Polychromatic418967fa.accept_10_4_1_7_1_371 4 151 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 151 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 3 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 151 247 (accept_3_3 2 151 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 151 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 1 151 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 151
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 98
  150 247 (Eq.refl Bool.true) (allA_succ_of_accept 97 150 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 97 150 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 150 247
  (Polychromatic418967fa.accept_7_5_3_2_1_249 96 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 150 247 (accept_3_3 95 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 150 247 (Polychromatic418967fa.accept_21_10_3_16_1_5909 94 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 150 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 93 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 150 247 (accept_3_3 92 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 150 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 91 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 150 247
  (Polychromatic418967fa.accept_7_6_3_2_1_461 90 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 150 247 (accept_3_3 89 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 150 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 88 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 150 247 (Polychromatic418967fa.accept_23_18_12_17_1_14949 87 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 150 247 (accept_3_3 86 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 150 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 85 150 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 150 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 84 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 150 247 (accept_3_3 83 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 150 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 82 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 150 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 81 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 150 247 (accept_3_3 80 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 150 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 79 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 150 247
  (Polychromatic418967fa.accept_7_1_3_2_1_13 78 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 150 247 (accept_3_3 77 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 150 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 76 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 150 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 75 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 150 247 (accept_3_3 74 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 150 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 150 247
  (Polychromatic418967fa.accept_17_4_14_9_1_5105 72 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 150 247 (accept_3_3 71 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 150 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 70 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 150 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 150 247 (accept_3_3 68 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 150 247 (Polychromatic418967fa.accept_22_1_18_5_1_14948 67 150 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 150 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 66 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 150 247 (accept_3_3 65 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 150 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 64 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 150 247 (Polychromatic418967fa.accept_16_15_6_7_1_4512 63 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 150 247 (accept_3_3 62 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 150 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 150 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 150 247
  (Polychromatic418967fa.accept_21_18_3_16_1_5833 60 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 150 247 (accept_3_3 59 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 150 247 (Polychromatic418967fa.accept_20_18_10_7_1_9245 58 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 150 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 57
  150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 150 247 (accept_3_3 56
  150 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 150 247
  (Polychromatic418967fa.accept_7_6_3_2_1_461 55 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 150 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 54 150 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 150 247 (accept_3_3 53 150 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 150 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 52 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 150 247
  (Polychromatic418967fa.accept_20_11_10_7_1_9280 51 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 150 247 (accept_3_3 50 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 150 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 150 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 150 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 48 150 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 150 247 (accept_3_3 47 150 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 150 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 46
  150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 150 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 45 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 150 247 (accept_3_3 44 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 150 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 43 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 150 247 (Polychromatic418967fa.accept_11_9_7_5_1_749 42 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 150 247 (accept_3_3 41 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 150 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 40 150 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 150 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 39 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 150 247 (accept_3_3 38 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 150 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 150 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 36 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 150 247 (accept_3_3 35 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 150 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 34 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 150 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 33 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 150 247 (accept_3_3 32 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 150 247 (Polychromatic418967fa.accept_11_9_7_5_1_749 31 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 150 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 30 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 150 247 (accept_3_3 29 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 150 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 28 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 150 247
  (Polychromatic418967fa.accept_7_6_3_2_1_461 27 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 150 247 (accept_3_3 26 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 150 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 150 247 (Polychromatic418967fa.accept_22_2_18_5_1_11834 24 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 150 247 (accept_3_3 23 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 150 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 22 150 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 150 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 150 247 (accept_3_3 20 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 150 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 19 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 150 247 (Polychromatic418967fa.accept_20_18_10_7_1_9245 18 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 150 247 (accept_3_3 17 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 150 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 16 150 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 150 247
  (Polychromatic418967fa.accept_7_1_3_2_1_13 15 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 150 247 (accept_3_3 14 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 150 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 150 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 12 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 150 247 (accept_3_3 11 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 150 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 10 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 150 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 150 247 (accept_3_3 8 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  150 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 7 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 150 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 6 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 150 247 (accept_3_3 5 150 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 150 247 (Polychromatic418967fa.accept_17_4_14_9_1_5105 4 150 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 150 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 3 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 150 247 (accept_3_3 2 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  150 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 150 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 150
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 99
  149 247 (Eq.refl Bool.true) (allA_of_3_1 99 149 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 100 148 247
  (Eq.refl Bool.true) (allA_succ_of_accept 99 148 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 99 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 148 247 (accept_3_3 98 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 148 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 97 148 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 148 247
  (Polychromatic418967fa.accept_15_6_13_7_1_222 96 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 148 247 (accept_3_3 95 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 148 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 94 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 148 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 93 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 148 247 (accept_3_3 92 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 148 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 91 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 148 247
  (Polychromatic418967fa.accept_7_6_1_2_1_230 90 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 148 247 (accept_3_3 89 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 148 247 (Polychromatic418967fa.accept_16_8_4_7_1_3390 88 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 148 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 87 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 148 247 (accept_3_3 86 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 148 247 (Polychromatic418967fa.accept_10_5_8_7_1_2174 85 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 148 247
  (Polychromatic418967fa.accept_15_9_13_7_1_1361 84 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 148 247 (accept_3_3 83 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 148 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 82 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 148 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 81 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 148 247 (accept_3_3 80 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 148 247 (Polychromatic418967fa.accept_10_9_8_7_1_714 79 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 148 247
  (Polychromatic418967fa.accept_16_14_4_7_1_2380 78 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 148 247 (accept_3_3 77 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 148 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 76 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 148 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 75 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 148 247 (accept_3_3 74 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 148 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 73 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 148 247
  (Polychromatic418967fa.accept_16_8_4_7_1_3390 72 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 148 247 (accept_3_3 71 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 148 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 70 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 148 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 69 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 148 247 (accept_3_3 68 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 148 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 67 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 148 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 66 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 148 247 (accept_3_3 65 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 148 247 (Polychromatic418967fa.accept_18_10_4_13_1_3296 64 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 148 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 63 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 148 247 (accept_3_3 62 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 148 247 (Polychromatic418967fa.accept_16_13_4_7_1_1537 61 148 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 148 247
  (Polychromatic418967fa.accept_16_12_4_7_1_3391 60 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 148 247 (accept_3_3 59 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 148 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 58 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 148 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 57 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 148 247 (accept_3_3 56 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 148 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 55 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 148 247
  (Polychromatic418967fa.accept_15_9_13_7_1_1361 54 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 148 247 (accept_3_3 53 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 148 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 52 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 148 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 51 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 148 247 (accept_3_3 50 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 148 247 (Polychromatic418967fa.accept_10_9_8_7_1_714 49 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 148 247
  (Polychromatic418967fa.accept_7_6_1_2_1_230 48 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 148 247 (accept_3_3 47 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 148 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 46 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 148 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 45 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 148 247 (accept_3_3 44 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 148 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 43 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 148 247
  (Polychromatic418967fa.accept_22_20_16_5_1_8693 42 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 148 247 (accept_3_3 41 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 148 247 (Polychromatic418967fa.accept_16_8_4_7_1_3390 40 148 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 148 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 39 148 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 148 247 (accept_3_3 38 148 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 148 247
  (Polychromatic418967fa.accept_20_17_8_7_1_7859 37 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 148 247 (Polychromatic418967fa.accept_15_6_13_7_1_222 36 148 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 148 247 (accept_3_3 35 148 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 148 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 34 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 148 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 33
  148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 148 247 (accept_3_3 32
  148 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 148 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 31 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 148 247 (Polychromatic418967fa.accept_16_14_4_7_1_2380 30 148 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 148 247 (accept_3_3 29 148 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 148 247 (Polychromatic418967fa.accept_16_12_4_7_1_3391 28 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 148 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 148 247 (accept_3_3 26 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 148 247 (Polychromatic418967fa.accept_10_5_8_7_1_2174 25 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 148 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 24 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 148 247 (accept_3_3 23 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 148 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 22 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 148 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 148 247 (accept_3_3 20 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 148 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 19 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 148 247 (Polychromatic418967fa.accept_22_18_16_5_1_5387 18 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 148 247 (accept_3_3 17 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 148 247 (Polychromatic418967fa.accept_23_16_10_17_1_14852 16
  148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 148 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 148 247 (accept_3_3 14 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 148 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 13 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 148 247 (Polychromatic418967fa.accept_16_12_4_7_1_3391 12 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 148 247 (accept_3_3 11 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 148 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 10 148 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 148 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 148 247 (accept_3_3 8 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  148 247 (Polychromatic418967fa.accept_18_7_4_13_1_3315 7 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 148 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 6 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 148 247 (accept_3_3 5 148 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 148 247 (Polychromatic418967fa.accept_17_4_12_9_1_6379 4 148 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 148 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 148 247 (accept_3_3 2 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  148 247 (Polychromatic418967fa.accept_14_1_8_9_1_1312 1 148 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 148
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  101 147 247 (Eq.refl Bool.true) (allA_succ_of_accept 100 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 100 147
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 147 247
  (Polychromatic418967fa.accept_18_9_3_13_1_5905 99 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 147 247 (accept_3_3 98 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 147 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 97 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 147 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 96 147 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 147 247 (accept_3_3 95 147 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 94 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 147 247
  (Polychromatic418967fa.accept_12_9_3_7_1_924 93 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 147 247 (accept_3_3 92 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 147 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 91 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 147 247 (Polychromatic418967fa.accept_16_10_3_7_1_8094 90 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 147 247 (accept_3_3 89 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 147 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 147 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 87 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 147 247 (accept_3_3 86 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 147 247 (Polychromatic418967fa.accept_15_10_12_7_1_1358 85 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 147 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 84 147 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 147 247 (accept_3_3 83 147 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 82 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 147 247
  (Polychromatic418967fa.accept_12_9_3_7_1_924 81 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 147 247 (accept_3_3 80 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 147 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 79 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 147 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 78 147 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 147 247 (accept_3_3 77 147 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 147 247
  (Polychromatic418967fa.accept_14_5_7_9_1_3828 75 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 147 247 (accept_3_3 74 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 147 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 73 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 147 247 (Polychromatic418967fa.accept_14_2_7_9_1_2937 72 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 147 247 (accept_3_3 71 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 70 147 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 147 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 69 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 147 247 (accept_3_3 68 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 147 247 (Polychromatic418967fa.accept_22_1_15_5_1_10397 67 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 147 247 (Polychromatic418967fa.accept_15_6_12_7_1_1360 66 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 147 247 (accept_3_3 65 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 147 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 147 247
  (Polychromatic418967fa.accept_15_3_12_7_1_1346 63 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 147 247 (accept_3_3 62 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 147 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 61 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 147 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 60 147 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 147 247 (accept_3_3 59 147 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 147 247
  (Polychromatic418967fa.accept_12_9_3_7_1_924 57 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 147 247 (accept_3_3 56 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 147 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 55 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 147 247 (Polychromatic418967fa.accept_11_10_4_5_1_359 54 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 147 247 (accept_3_3 53 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 147 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 147 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 51 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 147 247 (accept_3_3 50 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 147 247 (Polychromatic418967fa.accept_15_4_12_7_1_3115 49 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 147 247 (Polychromatic418967fa.accept_15_3_12_7_1_1346 48 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 147 247 (accept_3_3 47 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 147 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 147 247
  (Polychromatic418967fa.accept_12_9_3_7_1_924 45 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 147 247 (accept_3_3 44 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 147 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 43 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 147 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 42 147 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 147 247 (accept_3_3 41 147 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 147 247
  (Polychromatic418967fa.accept_28_11_7_23_1_14947 39 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 147 247 (accept_3_3 38 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 147 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 37 147 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 147 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 36 147 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 147 247 (accept_3_3 35 147 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 34
  147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 147 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 33 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 147 247 (accept_3_3 32 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 147 247 (Polychromatic418967fa.accept_16_15_3_7_1_3389 31 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 147 247 (Polychromatic418967fa.accept_14_2_7_9_1_2937 30 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 147 247 (accept_3_3 29 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 147 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 147 247
  (Polychromatic418967fa.accept_16_11_3_7_1_2375 27 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 147 247 (accept_3_3 26 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 147 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 25 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 147 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 24 147 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 147 247 (accept_3_3 23 147 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 147 247
  (Polychromatic418967fa.accept_11_10_4_5_1_359 21 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 147 247 (accept_3_3 20 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 147 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 19 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 147 247 (Polychromatic418967fa.accept_15_3_12_7_1_1346 18 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 147 247 (accept_3_3 17 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 147 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 147 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 15 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 147 247 (accept_3_3 14 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 147 247 (Polychromatic418967fa.accept_27_13_12_4_1_14946 13 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 147 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 12 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 147 247 (accept_3_3 11 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 147 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 147 247
  (Polychromatic418967fa.accept_12_9_3_7_1_924 9 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 147 247 (accept_3_3 8 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  147 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 7 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 147 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 6 147 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 147 247 (accept_3_3 5 147 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 147 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 147 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 147 247
  (Polychromatic418967fa.accept_15_3_12_7_1_1346 3 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 147 247 (accept_3_3 2 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  147 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 1 147 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 147
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  102 146 247 (Eq.refl Bool.true) (allA_of_3_1 102 146 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 103 145
  247 (Eq.refl Bool.true) (allA_succ_of_accept 102 145 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 102 145 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 145 247 (accept_3_3 101 145 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 145 247
  (Polychromatic418967fa.accept_18_10_1_13_1_2192 100 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 145 247 (Polychromatic418967fa.accept_22_11_13_5_1_7084 99 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 145 247 (accept_3_3 98 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 145 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 97 145 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 145 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 96 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 145 247 (accept_3_3 95 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 145 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 94 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 145 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 93 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 145 247 (accept_3_3 92 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 145 247 (Polychromatic418967fa.accept_14_7_5_9_1_2911 91 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 145 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 90 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 145 247 (accept_3_3 89 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 145 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 88 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 145 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 87 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 145 247 (accept_3_3 86 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 145 247 (Polychromatic418967fa.accept_11_8_2_5_1_1769 85 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 145 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 84 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 145 247 (accept_3_3 83 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 145 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 82 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 145 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 81 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 145 247 (accept_3_3 80 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 145 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 79 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 145 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 78 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 145 247 (accept_3_3 77 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 145 247 (Polychromatic418967fa.accept_15_1_10_7_1_4087 76 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 145 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 75 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 145 247 (accept_3_3 74 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 145 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 73 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 145 247
  (Polychromatic418967fa.accept_10_2_5_7_1_1124 72 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 145 247 (accept_3_3 71 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 145 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 145 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 69 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 145 247 (accept_3_3 68 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 145 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 67 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 145 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 66 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 145 247 (accept_3_3 65 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 145 247 (Polychromatic418967fa.accept_15_4_10_7_1_1356 64 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 145 247 (Polychromatic418967fa.accept_10_3_5_7_1_330 63 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 145 247 (accept_3_3 62 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 145 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 61 145 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 145 247
  (Polychromatic418967fa.accept_7_4_5_2_1_243 60 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 145 247 (accept_3_3 59 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 145 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 145 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 57 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 145 247 (accept_3_3 56 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 145 247 (Polychromatic418967fa.accept_20_15_5_7_1_4791 55 145 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 145 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 54 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 145 247 (accept_3_3 53 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 145 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 52 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 145 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 51 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 145 247 (accept_3_3 50 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 145 247 (Polychromatic418967fa.accept_14_7_5_9_1_2911 49 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 145 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 48 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 145 247 (accept_3_3 47 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 145 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 145 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 45 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 145 247 (accept_3_3 44 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 145 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 43 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 145 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 42 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 145 247 (accept_3_3 41 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 145 247 (Polychromatic418967fa.accept_16_8_1_7_1_2355 40 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 145 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 39 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 145 247 (accept_3_3 38 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 145 247 (Polychromatic418967fa.accept_23_14_7_17_1_14945 37 145 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 145 247
  (Polychromatic418967fa.accept_22_14_13_5_1_14944 36 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 145 247 (accept_3_3 35 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 145 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 145 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 145 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 33 145 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 145 247 (accept_3_3 32 145 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 145 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 31
  145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 145 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 30 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 145 247 (accept_3_3 29 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 145 247 (Polychromatic418967fa.accept_10_8_5_7_1_358 28 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 145 247 (Polychromatic418967fa.accept_15_12_10_7_1_1357 27 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 145 247 (accept_3_3 26 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 145 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 25 145 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 145 247
  (Polychromatic418967fa.accept_7_3_5_2_1_17 24 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 145 247 (accept_3_3 23 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 145 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 145 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 21 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 145 247 (accept_3_3 20 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 145 247 (Polychromatic418967fa.accept_11_8_2_5_1_1769 19 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 145 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 18 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 145 247 (accept_3_3 17 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 145 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 16 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 145 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 15 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 145 247 (accept_3_3 14 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 145 247 (Polychromatic418967fa.accept_10_3_5_7_1_330 13 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 145 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 12 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 145 247 (accept_3_3 11 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 145 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 145 247 (Polychromatic418967fa.accept_20_9_5_7_1_6336 9 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 145 247 (accept_3_3 8 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 145 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 7 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 145 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 145 247 (accept_3_3 5 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  145 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 4 145 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 145 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 3 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 145 247 (accept_3_3 2 145 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 145 247 (Polychromatic418967fa.accept_15_1_10_7_1_4087 1 145 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 145
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  104 144 247 (Eq.refl Bool.true) (allA_succ_of_accept 103 144 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 103 144
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 144 247
  (Polychromatic418967fa.accept_10_2_4_7_1_352 102 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 144 247 (accept_3_3 101 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 144 247 (Polychromatic418967fa.accept_14_2_4_9_1_2121 100 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 144 247 (Polychromatic418967fa.accept_21_15_18_16_1_2942 99 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 144 247 (accept_3_3 98 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 144 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 97 144 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 144 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 96 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 144 247 (accept_3_3 95 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 144 247 (Polychromatic418967fa.accept_11_6_1_5_1_2388 94 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 144 247 (Polychromatic418967fa.accept_10_3_4_7_1_353 93 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 144 247 (accept_3_3 92 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 144 247 (Polychromatic418967fa.accept_10_1_4_7_1_374 91 144
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 144 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 90 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 144 247 (accept_3_3 89 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 144 247 (Polychromatic418967fa.accept_15_13_9_7_1_2194 88 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 144 247 (Polychromatic418967fa.accept_21_3_18_16_1_7331 87 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 144 247 (accept_3_3 86 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 144 247 (Polychromatic418967fa.accept_22_19_12_5_1_11813 85
  144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 144 247
  (Polychromatic418967fa.accept_17_16_8_9_1_1772 84 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 144 247 (accept_3_3 83 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 144 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 82 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 144 247 (Polychromatic418967fa.accept_10_1_4_7_1_374 81 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 144 247 (accept_3_3 80 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 144 247 (Polychromatic418967fa.accept_17_11_8_9_1_8919 79 144
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 144 247
  (Polychromatic418967fa.accept_21_15_18_16_1_2942 78 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 144 247 (accept_3_3 77 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 144 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 76 144 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 144 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 75 144 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 144 247 (accept_3_3 74 144 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 144 247 (Polychromatic418967fa.accept_10_3_4_7_1_353
  73 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 144 247
  (Polychromatic418967fa.accept_10_2_4_7_1_352 72 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 144 247 (accept_3_3 71 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 144 247 (Polychromatic418967fa.accept_22_4_12_5_1_11851 70 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 144 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 69 144 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 144 247 (accept_3_3 68 144 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 144 247 (Polychromatic418967fa.accept_17_16_8_9_1_1772 67 144 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 144 247
  (Polychromatic418967fa.accept_21_3_18_16_1_7331 66 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 144 247 (accept_3_3 65 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 144 247 (Polychromatic418967fa.accept_25_14_19_22_1_14943 64 144 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 144 247 (Polychromatic418967fa.accept_10_3_4_7_1_353
  63 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 144 247 (accept_3_3 62
  144 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 144 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 61 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 144 247 (Polychromatic418967fa.accept_22_16_12_5_1_8691 60 144 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 144 247 (accept_3_3 59 144 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 144 247 (Polychromatic418967fa.accept_14_2_4_9_1_2121 58 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 144 247
  (Polychromatic418967fa.accept_17_6_8_9_1_1771 57 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 144 247 (accept_3_3 56 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 144 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 55 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 144 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 54 144 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 144 247 (accept_3_3 53 144 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 144 247 (Polychromatic418967fa.accept_10_2_4_7_1_352 52 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 144 247
  (Polychromatic418967fa.accept_10_1_4_7_1_374 51 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 144 247 (accept_3_3 50 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 144 247 (Polychromatic418967fa.accept_25_24_19_22_1_14942 49 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 144 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 48 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 144 247 (accept_3_3 47 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 144 247 (Polychromatic418967fa.accept_15_1_9_7_1_3130 46 144
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 144 247
  (Polychromatic418967fa.accept_17_11_8_9_1_8919 45 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 144 247 (accept_3_3 44 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 144 247 (Polychromatic418967fa.accept_10_3_4_7_1_353 43 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 144 247 (Polychromatic418967fa.accept_10_2_4_7_1_352 42 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 144 247 (accept_3_3 41 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 144 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 40 144 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 144 247
  (Polychromatic418967fa.accept_11_6_1_5_1_2388 39 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 144 247 (accept_3_3 38 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 144 247 (Polychromatic418967fa.accept_20_17_4_7_1_4808 37 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 144 247 (Polychromatic418967fa.accept_21_15_18_16_1_2942 36 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 144 247 (accept_3_3 35 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 144 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 34 144 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 144 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 33 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 144 247 (accept_3_3 32 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 144 247 (Polychromatic418967fa.accept_10_1_4_7_1_374 31 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 144 247 (Polychromatic418967fa.accept_14_2_4_9_1_2121 30 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 144 247 (accept_3_3 29 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 144 247 (Polychromatic418967fa.accept_11_6_1_5_1_2388 28 144
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 144 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 27 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 144 247 (accept_3_3 26 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 144 247 (Polychromatic418967fa.accept_23_2_6_17_1_14941 25 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 144 247 (Polychromatic418967fa.accept_21_3_18_16_1_7331 24 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 144 247 (accept_3_3 23 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 144 247 (Polychromatic418967fa.accept_10_2_4_7_1_352 22 144
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 144 247
  (Polychromatic418967fa.accept_10_1_4_7_1_374 21 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 144 247 (accept_3_3 20 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 144 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 19 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 144 247 (Polychromatic418967fa.accept_17_1_8_9_1_1810 18 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 144 247 (accept_3_3 17 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 144 247 (Polychromatic418967fa.accept_14_2_4_9_1_2121 16 144
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 144 247
  (Polychromatic418967fa.accept_21_15_18_16_1_2942 15 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 144 247 (accept_3_3 14 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 144 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 13 144 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 144 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 12 144 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 144 247 (accept_3_3 11 144 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 144 247
  (Polychromatic418967fa.accept_23_10_6_17_1_14905 10 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 144 247 (Polychromatic418967fa.accept_26_9_14_13_1_14940 9 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 144 247 (accept_3_3 8 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 144 247 (Polychromatic418967fa.accept_22_7_12_5_1_14939 7 144
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 144 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 6 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 144 247 (accept_3_3 5 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  144 247 (Polychromatic418967fa.accept_22_4_12_5_1_11851 4 144 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 144 247 (Polychromatic418967fa.accept_10_3_4_7_1_353 3 144 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 144 247 (accept_3_3 2 144 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 144 247 (Polychromatic418967fa.accept_10_1_4_7_1_374 1 144 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 144
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 105 143 247 (Eq.refl Bool.true) (allA_of_3_1 105 143 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 106 142 247 (Eq.refl Bool.true) (allA_succ_of_accept 105 142 247 (Polychromatic418967fa.accept_4_1_2_3_1_9
  105 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 142 247 (accept_3_3
  104 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 142 247
  (Polychromatic418967fa.accept_11_4_10_5_1_1202 103 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 142 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 102 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 142 247 (accept_3_3 101 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 142 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 100 142
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 142 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 99 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 142 247 (accept_3_3 98 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 142 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 97 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 142 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 96 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 142 247 (accept_3_3 95 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 142 247 (Polychromatic418967fa.accept_10_4_2_7_1_373 94 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 142 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 93 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 142 247 (accept_3_3 92 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 142 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 91 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 142 247 (Polychromatic418967fa.accept_16_10_14_7_1_2372 90 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 142 247 (accept_3_3 89 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 142 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 88 142
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 142 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 87 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 142 247 (accept_3_3 86 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 142 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 85 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 142 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 84 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 142 247 (accept_3_3 83 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 142 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 82 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 142 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 81 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 142 247 (accept_3_3 80 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 142 247 (Polychromatic418967fa.accept_10_9_2_7_1_1096 79 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 142 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 78 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 142 247 (accept_3_3 77 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 142 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 76 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 142 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 75 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 142 247 (accept_3_3 74 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 142 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 142 247 (Polychromatic418967fa.accept_11_6_10_5_1_341 72 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 142 247 (accept_3_3 71 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 142 247 (Polychromatic418967fa.accept_11_4_10_5_1_1202 70 142
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 142 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 69 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 142 247 (accept_3_3 68 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 142 247 (Polychromatic418967fa.accept_14_11_2_9_1_5873 67 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 142 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 66 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 142 247 (accept_3_3 65 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 142 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 64 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 142 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 63 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 142 247 (accept_3_3 62 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 142 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 142 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 60 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 142 247 (accept_3_3 59 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 142 247 (Polychromatic418967fa.accept_16_10_14_7_1_2372 58 142 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 142 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 57 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 142 247 (accept_3_3 56 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 142 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 55 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 142 247 (Polychromatic418967fa.accept_10_4_2_7_1_373 54 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 142 247 (accept_3_3 53 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 142 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 52 142
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 142 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 51 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 142 247 (accept_3_3 50 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 142 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 142 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 48 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 142 247 (accept_3_3 47 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 142 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 46 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 142 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 45 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 142 247 (accept_3_3 44 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 142 247 (Polychromatic418967fa.accept_24_19_22_7_1_8111 43 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 142 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 42 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 142 247 (accept_3_3 41 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 142 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 40 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 142 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 142 247 (accept_3_3 38 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 142 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 142 247 (Polychromatic418967fa.accept_16_4_14_7_1_5641 36 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 142 247 (accept_3_3 35 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 142 247 (Polychromatic418967fa.accept_10_4_2_7_1_373 34 142
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 142 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 33 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 142 247 (accept_3_3 32 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 142 247 (Polychromatic418967fa.accept_16_15_14_7_1_10555 31 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 142 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 30 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 142 247 (accept_3_3 29 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 142 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 28 142 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 142 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 142 247 (accept_3_3 26 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 142 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 142 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 24 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 142 247 (accept_3_3 23 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 142 247 (Polychromatic418967fa.accept_26_22_12_13_1_7468 22 142 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 142 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 142 247 (accept_3_3 20 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 142 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 19 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 142 247 (Polychromatic418967fa.accept_14_4_2_9_1_2092 18 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 142 247 (accept_3_3 17 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 142 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 16 142
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 142 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 142 247 (accept_3_3 14 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 142 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 142 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 12 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 142 247 (accept_3_3 11 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 142 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 10 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 142 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 142 247 (accept_3_3 8 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  142 247 (Polychromatic418967fa.accept_14_7_2_9_1_2093 7 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 142 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 6 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 142 247 (accept_3_3 5 142 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 142 247 (Polychromatic418967fa.accept_10_4_2_7_1_373 4 142 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 142 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 142 247 (accept_3_3 2 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  142 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 142 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 142
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 107 141 247 (Eq.refl Bool.true) (allA_succ_of_accept 106 141 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 106 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 105 141 247 (Polychromatic418967fa.accept_16_9_13_7_1_1509 105 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 141 247 (accept_3_3 104 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 103 141 247 (Polychromatic418967fa.accept_15_13_6_7_1_1369 103 141 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 141 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 102 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 141 247 (accept_3_3 101 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 141 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 100 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 141 247 (Polychromatic418967fa.accept_12_3_9_7_1_472 99 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 141 247 (accept_3_3 98 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 141 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 97 141 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 141 247
  (Polychromatic418967fa.accept_10_6_1_7_1_342 96 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 141 247 (accept_3_3 95 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 141 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 94 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 141 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 93 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 141 247 (accept_3_3 92 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 141 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 91 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 141 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 90 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 141 247 (accept_3_3 89 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 141 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 141 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 87 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 141 247 (accept_3_3 86 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 141 247 (Polychromatic418967fa.accept_21_1_15_16_1_5891 85 141 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 141 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 84 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 141 247 (accept_3_3 83 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 141 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 82 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 141 247 (Polychromatic418967fa.accept_17_13_5_9_1_1762 81 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 141 247 (accept_3_3 80 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 141 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 79 141 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 141 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 78 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 141 247 (accept_3_3 77 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 141 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 141 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 75 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 141 247 (accept_3_3 74 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 141 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 73 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 141 247
  (Polychromatic418967fa.accept_15_12_6_7_1_1353 72 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 141 247 (accept_3_3 71 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 141 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 141 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 69 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 141 247 (accept_3_3 68 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 141 247 (Polychromatic418967fa.accept_22_1_9_5_1_10410 67 141 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 141 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 66 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 141 247 (accept_3_3 65 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 141 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 141 247 (Polychromatic418967fa.accept_12_3_9_7_1_472 63 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 141 247 (accept_3_3 62 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 141 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 61 141 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 141 247
  (Polychromatic418967fa.accept_21_18_15_16_1_2917 60 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 141 247 (accept_3_3 59 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 141 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 141 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 141 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 57 141 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 141 247 (accept_3_3 56 141 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 141 247 (Polychromatic418967fa.accept_7_6_1_2_1_230
  55 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 141 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 54 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 141 247 (accept_3_3 53 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 141 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 141 247 (Polychromatic418967fa.accept_11_7_9_5_1_338 51 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 141 247 (accept_3_3 50 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 141 247 (Polychromatic418967fa.accept_25_24_16_22_1_14938 49
  141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 141 247
  (Polychromatic418967fa.accept_7_6_1_2_1_230 48 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 141 247 (accept_3_3 47 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 141 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 141 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 45 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 141 247 (accept_3_3 44 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 141 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 43 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 141 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 42 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 141 247 (accept_3_3 41 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 141 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 141 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 39 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 141 247 (accept_3_3 38 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 141 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 37 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 141 247
  (Polychromatic418967fa.accept_10_6_1_7_1_342 36 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 141 247 (accept_3_3 35 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 141 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 141 247 (Polychromatic418967fa.accept_22_11_9_5_1_7083 33 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 141 247 (accept_3_3 32 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 141 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 31 141 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 141 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 30 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 141 247 (accept_3_3 29 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 141 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 141 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 27 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 141 247 (accept_3_3 26 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 141 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 25 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 141 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 24 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 141 247 (accept_3_3 23 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 141 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 141 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 21 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 141 247 (accept_3_3 20 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 141 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 19 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 141 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 18 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 141 247 (accept_3_3 17 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 141 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 141 247 (Polychromatic418967fa.accept_12_3_9_7_1_472 15 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 141 247 (accept_3_3 14 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 141 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 13 141 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 141 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 12 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 141 247 (accept_3_3 11 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 141 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 141 247 (Polychromatic418967fa.accept_16_9_13_7_1_1509 9 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 141 247 (accept_3_3 8 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 141 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 7 141 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 141 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 6 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 141 247 (accept_3_3 5 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  141 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 141 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 141 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 3 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 141 247 (accept_3_3 2 141 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 141 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 1 141 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 141
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 108 140 247 (Eq.refl Bool.true) (allA_of_3_1 108 140 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 109 139 247 (Eq.refl Bool.true) (allA_succ_of_accept 108 139 247
  (Polychromatic418967fa.accept_7_3_6_2_1_90 108 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 139 247 (accept_3_3 107 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 139 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 106 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 139 247 (Polychromatic418967fa.accept_25_5_14_22_1_14937 105 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 139 247 (accept_3_3 104 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 139 247 (Polychromatic418967fa.accept_17_1_3_9_1_958 103 139
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 139 247
  (Polychromatic418967fa.accept_7_4_6_2_1_451 102 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 139 247 (accept_3_3 101 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 139 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 100 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 139 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 99 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 139 247 (accept_3_3 98 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 97 139 247 (Polychromatic418967fa.accept_11_9_7_5_1_749 97 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 139 247
  (Polychromatic418967fa.accept_17_11_3_9_1_6387 96 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 139 247 (accept_3_3 95 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 139 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 94 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 139 247 (Polychromatic418967fa.accept_15_3_4_7_1_1352 93 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 139 247 (accept_3_3 92 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 139 247 (Polychromatic418967fa.accept_17_6_3_9_1_7739 91 139
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 139 247
  (Polychromatic418967fa.accept_20_10_19_7_1_14881 90 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 139 247 (accept_3_3 89 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 139 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 88 139 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 139 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 87 139 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 139 247 (accept_3_3 86 139 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 139 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 85
  139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 139 247
  (Polychromatic418967fa.accept_8_4_3_7_1_491 84 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 139 247 (accept_3_3 83 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 139 247 (Polychromatic418967fa.accept_10_2_9_7_1_720 82 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 139 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 81 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 139 247 (accept_3_3 80 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 139 247 (Polychromatic418967fa.accept_16_15_11_7_1_6951 79 139 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 139 247
  (Polychromatic418967fa.accept_7_1_6_2_1_18 78 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 139 247 (accept_3_3 77 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 139 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 76 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 139 247 (Polychromatic418967fa.accept_11_9_7_5_1_749 75 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 139 247 (accept_3_3 74 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 139 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 73 139 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 139 247
  (Polychromatic418967fa.accept_10_2_9_7_1_720 72 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 139 247 (accept_3_3 71 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 139 247 (Polychromatic418967fa.accept_15_10_4_7_1_3127 70 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 139 247 (Polychromatic418967fa.accept_16_5_11_7_1_5635 69 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 139 247 (accept_3_3 68 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 139 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 67 139 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 139 247
  (Polychromatic418967fa.accept_7_3_6_2_1_90 66 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 139 247 (accept_3_3 65 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 139 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 64 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 139 247 (Polychromatic418967fa.accept_15_3_4_7_1_1352 63 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 139 247 (accept_3_3 62 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 139 247 (Polychromatic418967fa.accept_17_10_3_9_1_14826 61 139
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 139 247
  (Polychromatic418967fa.accept_7_4_6_2_1_451 60 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 139 247 (accept_3_3 59 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 139 247 (Polychromatic418967fa.accept_10_8_9_7_1_1118 58 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 139 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 57 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 139 247 (accept_3_3 56 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 139 247 (Polychromatic418967fa.accept_15_10_4_7_1_3127 55 139 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 139 247
  (Polychromatic418967fa.accept_37_17_28_25_1_14936 54 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 139 247 (accept_3_3 53 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 139 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 52 139 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 139 247 (Polychromatic418967fa.accept_16_3_11_7_1_770 51 139
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 139 247 (accept_3_3 50 139
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 139 247
  (Polychromatic418967fa.accept_21_7_13_16_1_9068 49 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 139 247 (Polychromatic418967fa.accept_10_8_9_7_1_1118 48 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 139 247 (accept_3_3 47 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 139 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 46 139 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 139 247
  (Polychromatic418967fa.accept_7_3_6_2_1_90 45 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 139 247 (accept_3_3 44 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 139 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 43 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 139 247 (Polychromatic418967fa.accept_10_2_9_7_1_720 42 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 139 247 (accept_3_3 41 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 139 247 (Polychromatic418967fa.accept_15_10_4_7_1_3127 40 139
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 139 247
  (Polychromatic418967fa.accept_7_4_6_2_1_451 39 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 139 247 (accept_3_3 38 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 139 247 (Polychromatic418967fa.accept_16_5_11_7_1_5635 37 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 139 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 36 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 139 247 (accept_3_3 35 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 139 247 (Polychromatic418967fa.accept_16_2_11_7_1_2352 34 139 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 139 247
  (Polychromatic418967fa.accept_15_3_4_7_1_1352 33 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 139 247 (accept_3_3 32 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 139 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 31 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 139 247 (Polychromatic418967fa.accept_20_10_19_7_1_14881 30 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 139 247 (accept_3_3 29 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 139 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 28 139 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 139 247
  (Polychromatic418967fa.accept_15_12_4_7_1_3097 27 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 139 247 (accept_3_3 26 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 139 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 25 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 139 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 24 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 139 247 (accept_3_3 23 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 139 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 22 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 139 247
  (Polychromatic418967fa.accept_16_5_11_7_1_5635 21 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 139 247 (accept_3_3 20 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 139 247 (Polychromatic418967fa.accept_16_3_11_7_1_770 19 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 139 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 18 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 139 247 (accept_3_3 17 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 139 247 (Polychromatic418967fa.accept_22_16_7_5_1_8718 16 139 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 139 247
  (Polychromatic418967fa.accept_7_1_6_2_1_18 15 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 139 247 (accept_3_3 14 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 139 247 (Polychromatic418967fa.accept_24_13_19_7_1_8129 13 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 139 247 (Polychromatic418967fa.accept_8_4_3_7_1_491 12 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 139 247 (accept_3_3 11 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 139 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 10 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 139 247
  (Polychromatic418967fa.accept_11_9_7_5_1_749 9 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 139 247 (accept_3_3 8 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  139 247 (Polychromatic418967fa.accept_21_7_13_16_1_9068 7 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 139 247 (Polychromatic418967fa.accept_17_6_3_9_1_7739 6 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 139 247 (accept_3_3 5 139 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 139 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 4 139 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 139 247
  (Polychromatic418967fa.accept_7_3_6_2_1_90 3 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 139 247 (accept_3_3 2 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  139 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 1 139 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 139
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 110 138 247 (Eq.refl Bool.true) (allA_succ_of_accept 109 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9
  109 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 138 247
  (Polychromatic418967fa.accept_7_3_5_2_1_17 108 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 138 247 (accept_3_3 107 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 138 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 106 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 105 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 138 247 (accept_3_3 104 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 103 138 247 (Polychromatic418967fa.accept_29_16_22_15_1_14935 103 138 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 138 247
  (Polychromatic418967fa.accept_7_4_5_2_1_243 102 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 138 247 (accept_3_3 101 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 138 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 100 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 138 247 (Polychromatic418967fa.accept_10_9_8_7_1_714 99 138 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 138 247 (accept_3_3 98 138 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 97 138 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 138 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 96 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 138 247 (accept_3_3 95 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 138 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 94 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 93 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 138 247 (accept_3_3 92 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 138 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 91 138 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 138 247
  (Polychromatic418967fa.accept_20_10_18_7_1_13529 90 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 138 247 (accept_3_3 89 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 138 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 88 138 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 138 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 87 138 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 138 247 (accept_3_3 86 138 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 85
  138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 138 247
  (Polychromatic418967fa.accept_24_12_18_7_1_14934 84 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 138 247 (accept_3_3 83 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 138 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 82 138 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 81 138 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 138 247 (accept_3_3 80 138 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 138 247 (Polychromatic418967fa.accept_9_7_3_4_1_218
  79 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 138 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 78 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 138 247 (accept_3_3 77 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 138 247 (Polychromatic418967fa.accept_11_10_6_5_1_1239 76 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 138 247 (Polychromatic418967fa.accept_10_5_8_7_1_2174 75 138 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 138 247 (accept_3_3 74 138 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 138 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 138 247
  (Polychromatic418967fa.accept_15_12_3_7_1_4123 72 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 138 247 (accept_3_3 71 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 138 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 70 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 138 247 (accept_3_3 68 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 138 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 67 138 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 138 247
  (Polychromatic418967fa.accept_7_3_5_2_1_17 66 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 138 247 (accept_3_3 65 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 138 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 64 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 138 247 (Polychromatic418967fa.accept_14_7_12_9_1_2926 63 138 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 138 247 (accept_3_3 62 138 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 138 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 138 247
  (Polychromatic418967fa.accept_7_4_5_2_1_243 60 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 138 247 (accept_3_3 59 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 138 247 (Polychromatic418967fa.accept_17_7_2_9_1_6396 58 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 138 247 (accept_3_3 56 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 138 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 55 138 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 138 247
  (Polychromatic418967fa.accept_11_10_6_5_1_1239 54 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 138 247 (accept_3_3 53 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 138 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 52 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 138 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 51 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 138 247 (accept_3_3 50 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 138 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 138 247
  (Polychromatic418967fa.accept_21_6_12_16_1_10582 48 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 138 247 (accept_3_3 47 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 138 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 46 138 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 138 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 138 247 (accept_3_3 44 138 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 138 247 (Polychromatic418967fa.accept_9_7_3_4_1_218
  43 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 138 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 42 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 138 247 (accept_3_3 41 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 138 247 (Polychromatic418967fa.accept_15_10_3_7_1_715 40 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 138 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 39 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 138 247 (accept_3_3 38 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 138 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 138 247
  (Polychromatic418967fa.accept_24_12_18_7_1_14934 36 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 138 247 (accept_3_3 35 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 138 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 34 138 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 138 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 138 247 (accept_3_3 32 138 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 138 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 31
  138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 138 247
  (Polychromatic418967fa.accept_16_14_10_7_1_2363 30 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 138 247 (accept_3_3 29 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 138 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 28 138 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 138 247 (Polychromatic418967fa.accept_15_12_3_7_1_4123 27 138
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 138 247 (accept_3_3 26 138
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9
  25 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 138 247
  (Polychromatic418967fa.accept_7_3_5_2_1_17 24 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 138 247 (accept_3_3 23 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 138 247 (Polychromatic418967fa.accept_20_2_18_7_1_3394 22 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 21 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 138 247 (accept_3_3 20 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 138 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 19 138 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 138 247
  (Polychromatic418967fa.accept_7_4_5_2_1_243 18 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 138 247 (accept_3_3 17 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 138 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 16 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 138 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 15 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 138 247 (accept_3_3 14 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 138 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 138 247
  (Polychromatic418967fa.accept_11_1_6_5_1_1732 12 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 138 247 (accept_3_3 11 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 138 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 10 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 138 247 (accept_3_3 8 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 138 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 7 138 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 138 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 6 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 138 247 (accept_3_3 5 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  138 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 4 138 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 138 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 3 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 138 247 (accept_3_3 2 138 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 138 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 138 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 138
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 111 137 247 (Eq.refl Bool.true) (allA_of_3_1 111 137 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 112 136 247 (Eq.refl Bool.true) (allA_succ_of_accept 111 136 247 (Polychromatic418967fa.accept_6_3_4_1_1_8
  111 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 136 247 (accept_3_3
  110 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 136 247
  (Polychromatic418967fa.accept_11_10_4_5_1_359 109 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 108 136 247 (Polychromatic418967fa.accept_16_12_8_7_1_4530 108 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 136 247 (accept_3_3 107 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 106 136 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 106 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 105 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 136 247 (accept_3_3 104 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 136 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 103 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 136 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 102 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 136 247 (accept_3_3 101 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 136 247 (Polychromatic418967fa.accept_15_10_1_7_1_5207 100
  136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 99 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 136 247 (accept_3_3 98 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 136 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 97 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 136 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 96 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 136 247 (accept_3_3 95 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 136 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 94 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 93 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 136 247 (accept_3_3 92 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 136 247 (Polychromatic418967fa.accept_10_1_6_7_1_710 91 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 136 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 90 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 136 247 (accept_3_3 89 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 136 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 88 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 87 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 136 247 (accept_3_3 86 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 136 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 85 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 136 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 84 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 136 247 (accept_3_3 83 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 136 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 82 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 81 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 136 247 (accept_3_3 80 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 136 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 79 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 136 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 78 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 136 247 (accept_3_3 77 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 136 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 76 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 75 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 136 247 (accept_3_3 74 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 136 247 (Polychromatic418967fa.accept_10_3_6_7_1_2188 73 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 136 247 (Polychromatic418967fa.accept_21_9_10_16_1_7327 72 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 136 247 (accept_3_3 71 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 136 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 70 136 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 69 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 136 247 (accept_3_3 68 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 136 247 (Polychromatic418967fa.accept_21_4_10_16_1_13516 67 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 136 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 66 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 136 247 (accept_3_3 65 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 136 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 64 136 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 63 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 136 247 (accept_3_3 62 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 136 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 61 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 136 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 60 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 136 247 (accept_3_3 59 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 136 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 58 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 136 247 (accept_3_3 56 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 136 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 55 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 136 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 54 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 136 247 (accept_3_3 53 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 136 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 52 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 51 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 136 247 (accept_3_3 50 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 136 247 (Polychromatic418967fa.accept_16_1_8_7_1_3377 49 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 136 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 48 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 136 247 (accept_3_3 47 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 136 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 46 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 136 247 (accept_3_3 44 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 136 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 43 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 136 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 42 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 136 247 (accept_3_3 41 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 136 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 40 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 136 247 (accept_3_3 38 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 136 247 (Polychromatic418967fa.accept_18_1_10_13_1_500 37 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 136 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 36 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 136 247 (accept_3_3 35 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 136 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 34 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 136 247 (accept_3_3 32 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 136 247 (Polychromatic418967fa.accept_10_1_6_7_1_710 31 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 136 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 30 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 136 247 (accept_3_3 29 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 136 247 (Polychromatic418967fa.accept_16_12_8_7_1_4530 28 136 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 136 247 (accept_3_3 26 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 136 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 25 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 136 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 24 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 136 247 (accept_3_3 23 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 136 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 22 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 136 247 (accept_3_3 20 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 136 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 19 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 136 247 (Polychromatic418967fa.accept_22_18_4_5_1_10433 18 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 136 247 (accept_3_3 17 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 136 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 16 136 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 136 247 (accept_3_3 14 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 136 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 13 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 136 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 12 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 136 247 (accept_3_3 11 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 136 247 (Polychromatic418967fa.accept_11_10_4_5_1_359 10 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 136 247 (accept_3_3 8 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  136 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 7 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 136 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 6 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 136 247 (accept_3_3 5 136 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 136 247 (Polychromatic418967fa.accept_16_4_8_7_1_3396 4 136 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 136 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 136 247 (accept_3_3 2 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  136 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 1 136 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 136
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 113 135 247 (Eq.refl Bool.true) (allA_succ_of_accept 112 135 247
  (Polychromatic418967fa.accept_6_4_3_1_1_57 112 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 111 135 247 (Polychromatic418967fa.accept_18_3_9_13_1_1235 111 135 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 135 247 (accept_3_3 110 135 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 109 135 247 (Polychromatic418967fa.accept_21_4_9_16_1_7355 109 135 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 135 247
  (Polychromatic418967fa.accept_10_8_5_7_1_358 108 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 135 247 (accept_3_3 107 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 106 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 135 247 (Polychromatic418967fa.accept_12_9_3_7_1_924 105 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 135 247 (accept_3_3 104 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 135 247 (Polychromatic418967fa.accept_10_3_5_7_1_330 103 135
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 135 247
  (Polychromatic418967fa.accept_10_2_5_7_1_1124 102 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 135 247 (accept_3_3 101 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 100 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 135 247 (Polychromatic418967fa.accept_21_15_9_16_1_7341 99 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 135 247 (accept_3_3 98 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 135 247 (Polychromatic418967fa.accept_21_13_9_16_1_5860 97 135
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 135 247
  (Polychromatic418967fa.accept_11_8_3_5_1_355 96 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 135 247 (accept_3_3 95 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 94 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 135 247 (Polychromatic418967fa.accept_10_3_5_7_1_330 93 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 135 247 (accept_3_3 92 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 135 247 (Polychromatic418967fa.accept_17_6_16_9_1_5129 91 135
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 135 247
  (Polychromatic418967fa.accept_20_10_15_7_1_6312 90 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 135 247 (accept_3_3 89 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 135 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 135 247 (Polychromatic418967fa.accept_21_3_9_16_1_10597 87 135
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 135 247 (accept_3_3 86 135
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 135 247
  (Polychromatic418967fa.accept_11_8_3_5_1_355 85 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 135 247 (Polychromatic418967fa.accept_23_15_20_17_1_14933 84 135 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 135 247 (accept_3_3 83 135 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 82 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 135 247
  (Polychromatic418967fa.accept_12_9_3_7_1_924 81 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 135 247 (accept_3_3 80 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 135 247 (Polychromatic418967fa.accept_31_17_11_30_1_14932 79 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 135 247 (Polychromatic418967fa.accept_10_8_5_7_1_358 78 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 135 247 (accept_3_3 77 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 135 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 135 247
  (Polychromatic418967fa.accept_18_3_9_13_1_1235 75 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 135 247 (accept_3_3 74 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 135 247 (Polychromatic418967fa.accept_10_3_5_7_1_330 73 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 135 247 (Polychromatic418967fa.accept_10_2_5_7_1_1124 72 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 135 247 (accept_3_3 71 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 70 135 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 135 247
  (Polychromatic418967fa.accept_12_9_3_7_1_924 69 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 135 247 (accept_3_3 68 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 135 247 (Polychromatic418967fa.accept_21_4_9_16_1_7355 67 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 135 247 (Polychromatic418967fa.accept_21_3_9_16_1_10597 66 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 135 247 (accept_3_3 65 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 135 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 135 247
  (Polychromatic418967fa.accept_10_3_5_7_1_330 63 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 135 247 (accept_3_3 62 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 135 247 (Polychromatic418967fa.accept_17_10_16_9_1_5127 61 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 135 247 (Polychromatic418967fa.accept_18_6_9_13_1_3320 60 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 135 247 (accept_3_3 59 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 135 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 135 247
  (Polychromatic418967fa.accept_12_9_3_7_1_924 57 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 135 247 (accept_3_3 56 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 135 247 (Polychromatic418967fa.accept_21_13_9_16_1_5860 55 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 135 247 (Polychromatic418967fa.accept_21_12_9_16_1_11973 54 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 135 247 (accept_3_3 53 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 135 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 135 247
  (Polychromatic418967fa.accept_23_5_20_17_1_14931 51 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 135 247 (accept_3_3 50 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 135 247 (Polychromatic418967fa.accept_21_7_9_16_1_9027 49 135 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 135 247 (Polychromatic418967fa.accept_10_8_5_7_1_358 48 135
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 135 247 (accept_3_3 47 135
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 135 247
  (Polychromatic418967fa.accept_6_4_3_1_1_57 46 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 135 247 (Polychromatic418967fa.accept_12_9_3_7_1_924 45 135 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 135 247 (accept_3_3 44 135 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 135 247 (Polychromatic418967fa.accept_10_3_5_7_1_330 43 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 135 247
  (Polychromatic418967fa.accept_10_2_5_7_1_1124 42 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 135 247 (accept_3_3 41 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 135 247 (Polychromatic418967fa.accept_18_3_9_13_1_1235 39 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 135 247 (accept_3_3 38 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 135 247 (Polychromatic418967fa.accept_22_15_3_5_1_14930 37 135
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 135 247
  (Polychromatic418967fa.accept_21_15_9_16_1_7341 36 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 135 247 (accept_3_3 35 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 135 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 135 247 (Polychromatic418967fa.accept_10_3_5_7_1_330 33 135
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 135 247 (accept_3_3 32 135
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 135 247
  (Polychromatic418967fa.accept_21_10_9_16_1_9073 31 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 135 247 (Polychromatic418967fa.accept_11_8_3_5_1_355 30 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 135 247 (accept_3_3 29 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 135 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 135 247
  (Polychromatic418967fa.accept_17_10_16_9_1_5127 27 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 135 247 (accept_3_3 26 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 135 247 (Polychromatic418967fa.accept_17_8_16_9_1_8952 25 135 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 135 247 (Polychromatic418967fa.accept_18_6_9_13_1_3320 24 135
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 135 247 (accept_3_3 23 135
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 135 247
  (Polychromatic418967fa.accept_6_4_3_1_1_57 22 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 135 247 (Polychromatic418967fa.accept_12_9_3_7_1_924 21 135 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 135 247 (accept_3_3 20 135 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 135 247 (Polychromatic418967fa.accept_11_8_3_5_1_355 19 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 135 247
  (Polychromatic418967fa.accept_10_8_5_7_1_358 18 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 135 247 (accept_3_3 17 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 135 247 (Polychromatic418967fa.accept_21_15_9_16_1_7341 15 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 135 247 (accept_3_3 14 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 135 247 (Polychromatic418967fa.accept_10_3_5_7_1_330 13 135
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 135 247
  (Polychromatic418967fa.accept_10_2_5_7_1_1124 12 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 135 247 (accept_3_3 11 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 135 247 (Polychromatic418967fa.accept_12_9_3_7_1_924 9 135 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 135 247 (accept_3_3 8 135 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 135 247 (Polychromatic418967fa.accept_21_7_9_16_1_9027 7 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 135 247
  (Polychromatic418967fa.accept_17_6_16_9_1_5129 6 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 135 247 (accept_3_3 5 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  135 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 135 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 135 247 (Polychromatic418967fa.accept_10_3_5_7_1_330 3 135 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 135 247 (accept_3_3 2 135 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 135 247 (Polychromatic418967fa.accept_20_1_15_7_1_3405 1 135 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 135
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 114 134 247 (Eq.refl Bool.true) (allA_of_3_1 114 134 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 115 133 247 (Eq.refl Bool.true) (allA_succ_of_gcd 114 133 247 19 6 7 13 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 133 247 (accept_3_3 113 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 133 247 (Polychromatic418967fa.accept_18_4_7_13_1_3303 112
  133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 133 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 111 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 133 247 (accept_3_3 110 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 133 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 109 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 108 133 247 (Polychromatic418967fa.accept_16_12_5_7_1_2360 108 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 133 247 (accept_3_3 107 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 133 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 106 133
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 133 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 105 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 133 247 (accept_3_3 104 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 133 247 (Polychromatic418967fa.accept_14_5_7_9_1_3828 103 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 133 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 102 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 133 247 (accept_3_3 101 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 133 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 100 133
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 133 247
  (Polychromatic418967fa.accept_15_9_13_7_1_1361 99 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 133 247 (accept_3_3 98 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 133 247 (Polychromatic418967fa.accept_17_12_14_9_1_5079 97 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 133 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 96 133 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 95 133 247 19 5 7 13 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 94 133 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 94 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 93 133 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 93 133 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 133 247 (accept_3_3 92 133 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 91 133 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 91 133 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 133 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 90
  133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 133 247 (accept_3_3 89
  133 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 133 247
  (Polychromatic418967fa.accept_21_4_7_16_1_2938 88 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 87 133 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 87 133 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 133 247 (accept_3_3 86 133 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 85 133 247 (Polychromatic418967fa.accept_10_5_3_7_1_1108 85 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 133 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 84 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 133 247 (accept_3_3 83 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 133 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 82 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 133 247 (Polychromatic418967fa.accept_15_6_13_7_1_222 81 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 133 247 (accept_3_3 80 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 133 247 (Polychromatic418967fa.accept_25_4_8_22_1_14929 79 133
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 133 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 78 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 133 247 (accept_3_3 77 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76
  133 247 19 4 7 13 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept
  75 133 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 75 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 133 247 (accept_3_3 74 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 133 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 73 133 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 133 247 (Polychromatic418967fa.accept_11_6_1_5_1_2388 72 133
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 133 247 (accept_3_3 71 133
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 133 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 70 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 69 133 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 69 133 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 133 247 (accept_3_3 68 133 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 133 247 (Polychromatic418967fa.accept_21_4_7_16_1_2938 67 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 133 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 66 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 133 247 (accept_3_3 65 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 133 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 64 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 133 247 (Polychromatic418967fa.accept_17_12_14_9_1_5079 63 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 133 247 (accept_3_3 62 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 133 247 (Polychromatic418967fa.accept_11_6_1_5_1_2388 61 133
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 133 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 60 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 133 247 (accept_3_3 59 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 133 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 57 133 247 19 3 7 13 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 56 133 247 (accept_3_3 56 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 133 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 55 133 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 133 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 133 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 133 247 (accept_3_3 53 133 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 133 247
  (Polychromatic418967fa.accept_21_10_7_16_1_9036 52 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 133 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 51 133 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 133 247 (accept_3_3 50 133 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 133 247 (Polychromatic418967fa.accept_24_1_13_7_1_14928 49 133 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 133 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 48 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 133 247 (accept_3_3 47 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 133 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 133 247 (Polychromatic418967fa.accept_10_5_3_7_1_1108 45 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 133 247 (accept_3_3 44 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 133 247 (Polychromatic418967fa.accept_16_11_5_7_1_2395 43 133
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 133 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 42 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 133 247 (accept_3_3 41 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 133 247 (Polychromatic418967fa.accept_14_12_7_9_1_726 40 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 133 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 39 133 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 133 247 19 2 7 13 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 133 247
  (Polychromatic418967fa.accept_9_1_7_4_1_52 37 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 133 247 (Polychromatic418967fa.accept_10_6_3_7_1_2197 36 133 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 133 247 (accept_3_3 35 133 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 133 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 133 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 133 247 (Polychromatic418967fa.accept_9_6_7_4_1_212
  33 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 133 247 (accept_3_3 32
  133 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 133 247
  (Polychromatic418967fa.accept_21_10_7_16_1_9036 31 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 133 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 133 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 133 247 (accept_3_3 29 133 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 133 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 28 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 133 247
  (Polychromatic418967fa.accept_16_11_5_7_1_2395 27 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 133 247 (accept_3_3 26 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 133 247 (Polychromatic418967fa.accept_10_5_3_7_1_1108 25 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 133 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 24 133 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 133 247 (accept_3_3 23 133 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 133 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 133 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 21 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 133 247 (accept_3_3 20 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 19
  133 247 19 1 7 13 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept
  18 133 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 133 247 (accept_3_3 17 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 133 247 (Polychromatic418967fa.accept_10_6_3_7_1_2197 16 133 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 133 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 15 133 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 133 247 (accept_3_3 14 133 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 133 247
  (Polychromatic418967fa.accept_21_13_7_16_1_7351 13 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 133 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 12 133 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 133 247 (accept_3_3 11 133 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 133 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 133 247
  (Polychromatic418967fa.accept_15_9_13_7_1_1361 9 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 133 247 (accept_3_3 8 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  133 247 (Polychromatic418967fa.accept_27_7_25_4_1_14927 7 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 133 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 133 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 133 247 (accept_3_3 5 133 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 133 247 (Polychromatic418967fa.accept_10_4_3_7_1_1110 4 133 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 133 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 3 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 133 247 (accept_3_3 2 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  133 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 1 133 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 133
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 116 132 247 (Eq.refl Bool.true) (allA_succ_of_accept 115 132 247
  (Polychromatic418967fa.accept_7_3_6_2_1_90 115 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 114 132 247 (Polychromatic418967fa.accept_10_4_2_7_1_373 114 132 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 132 247 (accept_3_3 113 132 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 112 132 247 (Polychromatic418967fa.accept_17_10_13_9_1_3913 112 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 132 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 111 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 132 247 (accept_3_3 110 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 132 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 109 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 108 132 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 108 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 132 247 (accept_3_3 107 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 132 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 106 132
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 132 247
  (Polychromatic418967fa.accept_10_5_2_7_1_345 105 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 132 247 (accept_3_3 104 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 132 247 (Polychromatic418967fa.accept_25_3_7_22_1_14926 103 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 102 132 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 102 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 132 247 (accept_3_3 101 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 132 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 100 132
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 132 247
  (Polychromatic418967fa.accept_7_1_6_2_1_18 99 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 132 247 (accept_3_3 98 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 132 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 97 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 132 247 (Polychromatic418967fa.accept_15_6_12_7_1_1360 96 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 132 247 (accept_3_3 95 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 132 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 94 132 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 132 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 93 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 132 247 (accept_3_3 92 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 132 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 91 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 132 247 (Polychromatic418967fa.accept_17_5_13_9_1_9018 90 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 132 247 (accept_3_3 89 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 132 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 88 132 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 132 247
  (Polychromatic418967fa.accept_7_3_6_2_1_90 87 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 132 247 (accept_3_3 86 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 132 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 85 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 132 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 84 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 132 247 (accept_3_3 83 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 132 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 82 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 132 247
  (Polychromatic418967fa.accept_7_4_6_2_1_451 81 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 132 247 (accept_3_3 80 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 132 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 79 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 132 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 78 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 132 247 (accept_3_3 77 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 132 247 (Polychromatic418967fa.accept_16_12_4_7_1_3391 76 132 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 132 247
  (Polychromatic418967fa.accept_8_3_4_7_1_475 75 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 132 247 (accept_3_3 74 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 132 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 73 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 132 247 (Polychromatic418967fa.accept_16_8_4_7_1_3390 72 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 132 247 (accept_3_3 71 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 132 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 70 132 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 132 247
  (Polychromatic418967fa.accept_10_9_2_7_1_1096 69 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 132 247 (accept_3_3 68 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 132 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 67 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 132 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 66 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 132 247 (accept_3_3 65 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 132 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 64 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 132 247
  (Polychromatic418967fa.accept_15_3_12_7_1_1346 63 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 132 247 (accept_3_3 62 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 132 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 61 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 132 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 60 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 132 247 (accept_3_3 59 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 132 247 (Polychromatic418967fa.accept_26_6_2_13_1_14894 58 132 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 132 247
  (Polychromatic418967fa.accept_7_1_6_2_1_18 57 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 132 247 (accept_3_3 56 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 132 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 55 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 132 247 (Polychromatic418967fa.accept_10_4_2_7_1_373 54 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 132 247 (accept_3_3 53 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 132 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 52 132 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 132 247
  (Polychromatic418967fa.accept_8_3_4_7_1_475 51 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 132 247 (accept_3_3 50 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 132 247 (Polychromatic418967fa.accept_10_9_2_7_1_1096 49 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 132 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 48 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 132 247 (accept_3_3 47 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 132 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 46 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 132 247
  (Polychromatic418967fa.accept_7_3_6_2_1_90 45 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 132 247 (accept_3_3 44 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 132 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 43 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 132 247 (Polychromatic418967fa.accept_20_2_12_7_1_4799 42 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 132 247 (accept_3_3 41 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 132 247 (Polychromatic418967fa.accept_15_10_12_7_1_1358 40 132
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 132 247
  (Polychromatic418967fa.accept_7_4_6_2_1_451 39 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 132 247 (accept_3_3 38 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 132 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 37 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 132 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 36 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 132 247 (accept_3_3 35 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 132 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 34 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 132 247
  (Polychromatic418967fa.accept_15_3_12_7_1_1346 33 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 132 247 (accept_3_3 32 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 132 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 31 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 132 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 30 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 132 247 (accept_3_3 29 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 132 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 28 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 132 247
  (Polychromatic418967fa.accept_8_3_4_7_1_475 27 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 132 247 (accept_3_3 26 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 132 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 25 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 132 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 24 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 132 247 (accept_3_3 23 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 132 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 22 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 132 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 21 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 132 247 (accept_3_3 20 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 132 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 19 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 132 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 18 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 132 247 (accept_3_3 17 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 132 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 16 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 132 247
  (Polychromatic418967fa.accept_7_1_6_2_1_18 15 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 132 247 (accept_3_3 14 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 132 247 (Polychromatic418967fa.accept_16_13_4_7_1_1537 13 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 132 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 12 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 132 247 (accept_3_3 11 132 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 132 247 (Polychromatic418967fa.accept_7_3_6_2_1_90 10 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 132 247
  (Polychromatic418967fa.accept_10_9_2_7_1_1096 9 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 132 247 (accept_3_3 8 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  132 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 7 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 132 247 (Polychromatic418967fa.accept_15_6_12_7_1_1360 6 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 132 247 (accept_3_3 5 132 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 132 247 (Polychromatic418967fa.accept_7_4_6_2_1_451 4 132 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 132 247
  (Polychromatic418967fa.accept_7_3_6_2_1_90 3 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 132 247 (accept_3_3 2 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  132 247 (Polychromatic418967fa.accept_7_1_6_2_1_18 1 132 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 132
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 117 131 247 (Eq.refl Bool.true) (allA_of_3_1 117 131 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 118 130 247 (Eq.refl Bool.true) (allA_succ_of_gcd 117 130 247 13 9 10 19 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 116 130 247 (accept_3_3 116 130 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 130 247 (Polychromatic418967fa.accept_18_7_4_13_1_3315 115
  130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 130 247
  (Polychromatic418967fa.accept_14_2_4_9_1_2121 114 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 130 247 (accept_3_3 113 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  112 130 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 112 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 130 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 111 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 130 247 (accept_3_3 110 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 109 130 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 109 130 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 130 247
  (Polychromatic418967fa.accept_15_3_10_7_1_2196 108 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 130 247 (accept_3_3 107 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 130 247 (Polychromatic418967fa.accept_11_7_9_5_1_338 106 130 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 130 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 105 130 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 130 247 13 8 10 19 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 130 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 103 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 102 130 247 (Polychromatic418967fa.accept_15_12_10_7_1_1357 102 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 130 247 (accept_3_3 101 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 100 130 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 100 130 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 130 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 99 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 130 247 (accept_3_3 98 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 130 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 97 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 130 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 96 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 130 247 (accept_3_3 95 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 130 247 (Polychromatic418967fa.accept_15_4_10_7_1_1356 94 130 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 130 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 93 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 130 247 (accept_3_3 92 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 91
  130 247 13 7 10 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 90 130 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 90 130 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 130 247 (accept_3_3 89 130 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 130 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 88 130 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 130 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 87 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 130 247 (accept_3_3 86 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 130 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 85 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 130 247 (Polychromatic418967fa.accept_11_7_9_5_1_338 84 130 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 130 247 (accept_3_3 83 130 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 130 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 82 130 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 130 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 81 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 130 247 (accept_3_3 80 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 130 247 (Polychromatic418967fa.accept_15_4_10_7_1_1356 79 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 78 130 247 13 6 10 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 77 130 247 (accept_3_3 77 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 130 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 76 130 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 130 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 75 130 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 130 247 (accept_3_3 74 130 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 130 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 73
  130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 130 247
  (Polychromatic418967fa.accept_14_2_4_9_1_2121 72 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 130 247 (accept_3_3 71 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 130 247 (Polychromatic418967fa.accept_17_2_11_9_1_1739 70 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 130 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 130 247 (accept_3_3 68 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 130 247 (Polychromatic418967fa.accept_23_21_15_17_1_10022 67 130 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 130 247
  (Polychromatic418967fa.accept_23_20_15_17_1_14865 66 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 65 130 247 13 5 10 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 64 130 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 64 130 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 130 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 63 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 130 247 (accept_3_3 62 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 130 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 130 247 (Polychromatic418967fa.accept_16_12_2_7_1_6853 60 130 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 130 247 (accept_3_3 59 130 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 130 247 (Polychromatic418967fa.accept_14_2_4_9_1_2121 58 130
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 130 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 57 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 130 247 (accept_3_3 56 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 130 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 55 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 130 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 54 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 130 247 (accept_3_3 53 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 52 130 247 13 4 10 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 130 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 51 130 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 130 247 (accept_3_3 50 130 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 130 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 49
  130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 130 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 48 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 130 247 (accept_3_3 47 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 130 247 (Polychromatic418967fa.accept_15_1_10_7_1_4087 46 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 130 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 45 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 130 247 (accept_3_3 44 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 130 247 (Polychromatic418967fa.accept_16_11_2_7_1_3374 43 130 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 130 247
  (Polychromatic418967fa.accept_15_12_10_7_1_1357 42 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 130 247 (accept_3_3 41 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 130 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 40 130 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 130 247 13 3 10 19 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 130 247 (accept_3_3 38 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 130 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 130 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 130 247
  (Polychromatic418967fa.accept_17_2_11_9_1_1739 36 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 130 247 (accept_3_3 35 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 130 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 34 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 130 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 33 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 130 247 (accept_3_3 32 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 130 247 (Polychromatic418967fa.accept_15_1_10_7_1_4087 31 130 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 130 247
  (Polychromatic418967fa.accept_14_2_4_9_1_2121 30 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 130 247 (accept_3_3 29 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 130 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 28 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 130 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 27 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 130 247 13 2 10 19 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 130 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 25 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 130 247 (Polychromatic418967fa.accept_25_24_5_22_1_14925 24 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 130 247 (accept_3_3 23 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 130 247 (Polychromatic418967fa.accept_28_22_18_23_1_14924 22 130 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 130 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 130 247 (accept_3_3 20 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 130 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 19 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 130 247 (Polychromatic418967fa.accept_11_7_9_5_1_338 18 130 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 130 247 (accept_3_3 17 130 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 130 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 16 130
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 130 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 130 247 (accept_3_3 14 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 13
  130 247 13 1 10 19 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 12 130 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 12 130 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 130 247 (accept_3_3 11 130 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 130 247 (Polychromatic418967fa.accept_18_10_4_13_1_3296 10 130 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 130 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 9 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 130 247 (accept_3_3 8 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  130 247 (Polychromatic418967fa.accept_11_7_9_5_1_338 7 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 130 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 6 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 130 247 (accept_3_3 5 130 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 130 247 (Polychromatic418967fa.accept_12_4_10_7_1_149 4 130 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 130 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 130 247 (accept_3_3 2 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  130 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1 130 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 130
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 119 129 247 (Eq.refl Bool.true) (allA_succ_of_accept 118 129 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 118 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 117 129 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 117 129 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 129 247 (accept_3_3 116 129 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 115 129 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 115 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 129 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 114 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 129 247 (accept_3_3 113 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  112 129 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 112 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 129 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 111 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 129 247 (accept_3_3 110 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 129 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 109 129
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 129 247
  (Polychromatic418967fa.accept_10_8_9_7_1_1118 108 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 129 247 (accept_3_3 107 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 106 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 129 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 105 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 129 247 (accept_3_3 104 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 129 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 103 129
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 129 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 102 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 129 247 (accept_3_3 101 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 129 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 100 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 129 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 99 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 129 247 (accept_3_3 98 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 97 129 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 97 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 129 247
  (Polychromatic418967fa.accept_7_5_3_2_1_249 96 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 129 247 (accept_3_3 95 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 94 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 129 247 (Polychromatic418967fa.accept_21_9_3_16_1_1684 93 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 129 247 (accept_3_3 92 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 129 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 91 129 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 129 247
  (Polychromatic418967fa.accept_4_2_1_3_1_27 90 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 129 247 (accept_3_3 89 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 129 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 129 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 87 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 129 247 (accept_3_3 86 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 129 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 85 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 129 247
  (Polychromatic418967fa.accept_17_16_10_9_1_11361 84 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 129 247 (accept_3_3 83 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 82 129 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 129 247 (Polychromatic418967fa.accept_17_13_10_9_1_946 81 129
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 129 247 (accept_3_3 80 129
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 129 247
  (Polychromatic418967fa.accept_9_7_3_4_1_218 79 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 78 129 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 129 247 (accept_3_3 77 129 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 129 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 129 247 (Polychromatic418967fa.accept_7_5_3_2_1_249
  75 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 129 247 (accept_3_3 74
  129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 129 247
  (Polychromatic418967fa.accept_9_1_3_4_1_47 73 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 129 247 (Polychromatic418967fa.accept_10_2_9_7_1_720 72 129 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 129 247 (accept_3_3 71 129 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 70 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 129 247 (Polychromatic418967fa.accept_7_6_3_2_1_461
  69 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 129 247 (accept_3_3 68
  129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 129 247
  (Polychromatic418967fa.accept_17_16_10_9_1_11361 67 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 66 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 129 247 (accept_3_3 65 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 129 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 129 247
  (Polychromatic418967fa.accept_12_3_9_7_1_472 63 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 129 247 (accept_3_3 62 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 129 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 61 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 129 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 60 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 129 247 (accept_3_3 59 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 58 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 129 247
  (Polychromatic418967fa.accept_7_1_3_2_1_13 57 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 129 247 (accept_3_3 56 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 129 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 55 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 54 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 129 247 (accept_3_3 53 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 129 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 129 247
  (Polychromatic418967fa.accept_9_6_3_4_1_477 51 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 129 247 (accept_3_3 50 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 129 247 (Polychromatic418967fa.accept_21_7_3_16_1_7337 49 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 129 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 48 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 129 247 (accept_3_3 47 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 46 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 129 247
  (Polychromatic418967fa.accept_18_9_3_13_1_5905 45 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 129 247 (accept_3_3 44 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 129 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 43 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 42 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 129 247 (accept_3_3 41 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 129 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 129 247
  (Polychromatic418967fa.accept_12_3_9_7_1_472 39 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 129 247 (accept_3_3 38 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 129 247 (Polychromatic418967fa.accept_9_1_3_4_1_47 37 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 129 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 36 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 129 247 (accept_3_3 35 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 34 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 129 247
  (Polychromatic418967fa.accept_7_5_3_2_1_249 33 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 129 247 (accept_3_3 32 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 129 247 (Polychromatic418967fa.accept_15_1_9_7_1_3130 31 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 30 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 129 247 (accept_3_3 29 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 129 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 129 247
  (Polychromatic418967fa.accept_7_6_3_2_1_461 27 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 129 247 (accept_3_3 26 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 129 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 25 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 129 247 (Polychromatic418967fa.accept_9_6_3_4_1_477 24 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 129 247 (accept_3_3 23 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 22 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 129 247
  (Polychromatic418967fa.accept_29_21_13_15_1_14923 21 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 129 247 (accept_3_3 20 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 129 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 19 129 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 18 129 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 129 247 (accept_3_3 17 129 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 129 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 16
  129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 129 247
  (Polychromatic418967fa.accept_7_1_3_2_1_13 15 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 129 247 (accept_3_3 14 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 129 247 (Polychromatic418967fa.accept_7_6_3_2_1_461 13 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 129 247 (Polychromatic418967fa.accept_7_5_3_2_1_249 12 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 129 247 (accept_3_3 11 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 10 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 129 247
  (Polychromatic418967fa.accept_18_9_3_13_1_5905 9 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 129 247 (accept_3_3 8 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  129 247 (Polychromatic418967fa.accept_9_7_3_4_1_218 7 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 129 247 (Polychromatic418967fa.accept_4_2_1_3_1_27 6 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 129 247 (accept_3_3 5 129 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 129 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 129 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 129 247
  (Polychromatic418967fa.accept_11_3_8_5_1_336 3 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 129 247 (accept_3_3 2 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  129 247 (Polychromatic418967fa.accept_7_1_3_2_1_13 1 129 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 129
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 120 128 247 (Eq.refl Bool.true) (allA_of_3_1 120 128 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 121 127 247 (Eq.refl Bool.true) (allA_succ_of_accept 120 127 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 120 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 119 127 247 (accept_3_3 119 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  118 127 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 118 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 117 127 247 (Polychromatic418967fa.accept_25_17_2_22_1_7827 117 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 127 247 (accept_3_3 116 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 127 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 115 127
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 127 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 114 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 127 247 (accept_3_3 113 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  112 127 247 (Polychromatic418967fa.accept_21_7_1_16_1_9032 112 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 111 127 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 111 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 127 247 (accept_3_3 110 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 127 247 (Polychromatic418967fa.accept_11_10_6_5_1_1239 109
  127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 127 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 108 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 127 247 (accept_3_3 107 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 127 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 106 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 127 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 105 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 127 247 (accept_3_3 104 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 127 247 (Polychromatic418967fa.accept_17_1_8_9_1_1810 103 127
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 127 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 102 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 127 247 (accept_3_3 101 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 127 247 (Polychromatic418967fa.accept_11_1_6_5_1_1732 100 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 127 247 (Polychromatic418967fa.accept_16_3_15_7_1_3417 99 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 127 247 (accept_3_3 98 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 127 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 97 127 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 127 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 96 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 127 247 (accept_3_3 95 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 127 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 94 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 127 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 93 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 127 247 (accept_3_3 92 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 127 247 (Polychromatic418967fa.accept_16_11_15_7_1_5654 91 127 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 127 247
  (Polychromatic418967fa.accept_7_6_1_2_1_230 90 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 127 247 (accept_3_3 89 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 127 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 88 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 127 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 87 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 127 247 (accept_3_3 86 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 127 247 (Polychromatic418967fa.accept_22_19_17_5_1_10390 85 127 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 127 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 84 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 127 247 (accept_3_3 83 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 127 247 (Polychromatic418967fa.accept_18_10_1_13_1_2192 82 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 127 247 (Polychromatic418967fa.accept_25_6_2_22_1_14825 81 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 127 247 (accept_3_3 80 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 127 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 79 127 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 127 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 78 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 127 247 (accept_3_3 77 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 127 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 76 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 127 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 75 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 127 247 (accept_3_3 74 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 127 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 73 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 127 247
  (Polychromatic418967fa.accept_16_8_15_7_1_5658 72 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 127 247 (accept_3_3 71 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 127 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 70 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 127 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 69 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 127 247 (accept_3_3 68 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 127 247 (Polychromatic418967fa.accept_11_1_6_5_1_1732 67 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 127 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 66 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 127 247 (accept_3_3 65 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 127 247 (Polychromatic418967fa.accept_14_8_1_9_1_2085 64 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 127 247 (Polychromatic418967fa.accept_22_19_17_5_1_10390 63 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 127 247 (accept_3_3 62 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 127 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 61 127 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 127 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 60 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 127 247 (accept_3_3 59 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 127 247 (Polychromatic418967fa.accept_22_14_17_5_1_13436 58 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 127 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 57 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 127 247 (accept_3_3 56 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 127 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 55 127 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 127 247
  (Polychromatic418967fa.accept_11_10_6_5_1_1239 54 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 127 247 (accept_3_3 53 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 127 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 52 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 127 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 51 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 127 247 (accept_3_3 50 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 127 247 (Polychromatic418967fa.accept_21_7_1_16_1_9032 49 127 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 127 247
  (Polychromatic418967fa.accept_7_6_1_2_1_230 48 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 127 247 (accept_3_3 47 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 127 247 (Polychromatic418967fa.accept_16_14_15_7_1_5655 46 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 127 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 45 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 127 247 (accept_3_3 44 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 127 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 43 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 127 247
  (Polychromatic418967fa.accept_9_6_1_4_1_474 42 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 127 247 (accept_3_3 41 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 127 247 (Polychromatic418967fa.accept_16_8_15_7_1_5658 40 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 127 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 39 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 127 247 (accept_3_3 38 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 127 247 (Polychromatic418967fa.accept_27_10_19_4_1_14922 37 127 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 127 247
  (Polychromatic418967fa.accept_14_8_1_9_1_2085 36 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 127 247 (accept_3_3 35 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 127 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 34 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 127 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 33 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 127 247 (accept_3_3 32 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 127 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 31 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 127 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 30 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 127 247 (accept_3_3 29 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 127 247 (Polychromatic418967fa.accept_17_11_8_9_1_8919 28 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 127 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 27 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 127 247 (accept_3_3 26 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 127 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 25 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 127 247
  (Polychromatic418967fa.accept_7_3_1_2_1_247 24 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 127 247 (accept_3_3 23 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 127 247 (Polychromatic418967fa.accept_14_8_1_9_1_2085 22 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 127 247 (Polychromatic418967fa.accept_9_3_1_4_1_216 21 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 127 247 (accept_3_3 20 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 127 247 (Polychromatic418967fa.accept_16_3_15_7_1_3417 19 127 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 127 247
  (Polychromatic418967fa.accept_17_1_8_9_1_1810 18 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 127 247 (accept_3_3 17 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 127 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 16 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 127 247 (Polychromatic418967fa.accept_9_6_1_4_1_474 15 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 127 247 (accept_3_3 14 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 127 247 (Polychromatic418967fa.accept_7_6_1_2_1_230 13 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 127 247
  (Polychromatic418967fa.accept_9_3_1_4_1_216 12 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 127 247 (accept_3_3 11 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 127 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 10 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 127 247 (Polychromatic418967fa.accept_25_9_2_22_1_14921 9 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 127 247 (accept_3_3 8 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 127 247 (Polychromatic418967fa.accept_9_7_1_4_1_217 7 127 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 127 247
  (Polychromatic418967fa.accept_7_6_1_2_1_230 6 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 127 247 (accept_3_3 5 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  127 247 (Polychromatic418967fa.accept_22_4_17_5_1_14920 4 127 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 127 247 (Polychromatic418967fa.accept_7_3_1_2_1_247 3 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 127 247 (accept_3_3 2 127 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 127 247 (Polychromatic418967fa.accept_11_1_6_5_1_1732 1 127 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 127
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 122 126 247 (Eq.refl Bool.true) (allA_succ_of_accept 121 126 247 (Polychromatic418967fa.accept_4_1_2_3_1_9
  121 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 126 247
  (Polychromatic418967fa.accept_22_10_16_5_1_14917 120 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 119 126 247 (accept_3_3 119 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 126 247 (Polychromatic418967fa.accept_15_13_6_7_1_1369 118 126 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 126 247 (Polychromatic418967fa.accept_4_1_2_3_1_9
  117 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 126 247 (accept_3_3
  116 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 126 247
  (Polychromatic418967fa.accept_27_7_18_4_1_14846 115 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 114 126 247 (Polychromatic418967fa.accept_24_18_6_7_1_8150 114 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 126 247 (accept_3_3 113 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 126 247 (Polychromatic418967fa.accept_20_12_6_7_1_7875 112
  126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 126 247
  (Polychromatic418967fa.accept_10_1_6_7_1_710 111 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 126 247 (accept_3_3 110 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 126 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 109 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 108 126 247 (Polychromatic418967fa.accept_22_20_16_5_1_8693 108 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 126 247 (accept_3_3 107 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 126 247 (Polychromatic418967fa.accept_15_1_6_7_1_6282 106 126
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 126 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 105 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 126 247 (accept_3_3 104 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 126 247 (Polychromatic418967fa.accept_10_3_6_7_1_2188 103 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 126 247 (Polychromatic418967fa.accept_15_12_6_7_1_1353 102 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 126 247 (accept_3_3 101 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 126 247 (Polychromatic418967fa.accept_16_4_14_7_1_5641 100
  126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 126 247
  (Polychromatic418967fa.accept_20_19_6_7_1_9289 99 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 126 247 (accept_3_3 98 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 126 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 97 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 126 247 (Polychromatic418967fa.accept_20_16_6_7_1_10779 96 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 126 247 (accept_3_3 95 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 126 247 (Polychromatic418967fa.accept_26_16_22_13_1_9495 94
  126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 126 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 93 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 126 247 (accept_3_3 92 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 126 247 (Polychromatic418967fa.accept_10_1_6_7_1_710 91 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 126 247 (Polychromatic418967fa.accept_16_10_14_7_1_2372 90 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 126 247 (accept_3_3 89 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 126 247 (Polychromatic418967fa.accept_15_13_6_7_1_1369 88 126
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 126 247
  (Polychromatic418967fa.accept_15_12_6_7_1_1353 87 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 126 247 (accept_3_3 86 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 126 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 85 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 126 247 (Polychromatic418967fa.accept_16_4_14_7_1_5641 84 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 126 247 (accept_3_3 83 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 126 247 (Polychromatic418967fa.accept_23_13_11_17_1_10011 82
  126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 126 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 81 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 126 247 (accept_3_3 80 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 126 247 (Polychromatic418967fa.accept_16_15_14_7_1_10555 79 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 126 247 (Polychromatic418967fa.accept_22_12_16_5_1_7020 78 126 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 126 247 (accept_3_3 77 126 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 126 247 (Polychromatic418967fa.accept_15_1_6_7_1_6282
  76 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 126 247
  (Polychromatic418967fa.accept_22_9_16_5_1_14831 75 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 126 247 (accept_3_3 74 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 126 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 73 126 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 126 247 (Polychromatic418967fa.accept_15_12_6_7_1_1353 72 126
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 126 247 (accept_3_3 71 126
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 126 247
  (Polychromatic418967fa.accept_17_2_7_9_1_2796 70 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 69 126 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 69 126 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 126 247 (accept_3_3 68 126 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 126 247 (Polychromatic418967fa.accept_22_1_16_5_1_14919 67 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 126 247
  (Polychromatic418967fa.accept_17_15_7_9_1_1809 66 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 126 247 (accept_3_3 65 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 126 247 (Polychromatic418967fa.accept_22_20_16_5_1_8693 64 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 126 247 (Polychromatic418967fa.accept_10_3_6_7_1_2188 63 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 126 247 (accept_3_3 62 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 126 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 61 126 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 126 247
  (Polychromatic418967fa.accept_24_12_6_7_1_13305 60 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 126 247 (accept_3_3 59 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 126 247 (Polychromatic418967fa.accept_15_13_6_7_1_1369 58 126 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 126 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 57 126 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 126 247 (accept_3_3 56 126 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 126 247
  (Polychromatic418967fa.accept_22_11_16_5_1_14918 55 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 126 247 (Polychromatic418967fa.accept_22_10_16_5_1_14917 54 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 126 247 (accept_3_3 53 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 126 247 (Polychromatic418967fa.accept_16_4_14_7_1_5641 52 126
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 126 247
  (Polychromatic418967fa.accept_10_1_6_7_1_710 51 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 126 247 (accept_3_3 50 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 126 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 49 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 126 247 (Polychromatic418967fa.accept_25_23_1_22_1_14916 48 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 126 247 (accept_3_3 47 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 126 247 (Polychromatic418967fa.accept_15_1_6_7_1_6282 46 126
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 126 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 45 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 126 247 (accept_3_3 44 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 126 247 (Polychromatic418967fa.accept_10_3_6_7_1_2188 43 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 126 247 (Polychromatic418967fa.accept_15_12_6_7_1_1353 42 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 126 247 (accept_3_3 41 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 126 247 (Polychromatic418967fa.accept_22_18_16_5_1_5387 40 126
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 126 247
  (Polychromatic418967fa.accept_17_5_7_9_1_5122 39 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 126 247 (accept_3_3 38 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 126 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 37 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 126 247 (Polychromatic418967fa.accept_16_4_14_7_1_5641 36 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 126 247 (accept_3_3 35 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 126 247 (Polychromatic418967fa.accept_22_12_16_5_1_7020 34 126
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 126 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 33 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 126 247 (accept_3_3 32 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 126 247 (Polychromatic418967fa.accept_10_1_6_7_1_710 31 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 126 247 (Polychromatic418967fa.accept_23_7_11_17_1_14915 30 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 126 247 (accept_3_3 29 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 126 247 (Polychromatic418967fa.accept_15_13_6_7_1_1369 28 126
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 126 247
  (Polychromatic418967fa.accept_15_12_6_7_1_1353 27 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 126 247 (accept_3_3 26 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 126 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 25 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 126 247 (Polychromatic418967fa.accept_23_1_11_17_1_14914 24 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 126 247 (accept_3_3 23 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 126 247 (Polychromatic418967fa.accept_17_5_7_9_1_5122 22 126
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 126 247
  (Polychromatic418967fa.accept_4_1_2_3_1_9 21 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 126 247 (accept_3_3 20 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 126 247 (Polychromatic418967fa.accept_17_2_7_9_1_2796 19 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 126 247 (Polychromatic418967fa.accept_22_18_16_5_1_5387 18 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 126 247 (accept_3_3 17 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 126 247 (Polychromatic418967fa.accept_15_1_6_7_1_6282 16 126
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 126 247
  (Polychromatic418967fa.accept_16_15_14_7_1_10555 15 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 126 247 (accept_3_3 14 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 126 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 13 126 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 126 247 (Polychromatic418967fa.accept_15_12_6_7_1_1353 12 126
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 126 247 (accept_3_3 11 126
  247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 126 247
  (Polychromatic418967fa.accept_16_10_14_7_1_2372 10 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 126 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 9 126 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 126 247 (accept_3_3 8 126 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 126 247 (Polychromatic418967fa.accept_22_7_16_5_1_14913 7 126 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 126 247
  (Polychromatic418967fa.accept_23_6_11_17_1_14912 6 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 126 247 (accept_3_3 5 126 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 126 247 (Polychromatic418967fa.accept_16_4_14_7_1_5641 4 126 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 126 247 (Polychromatic418967fa.accept_10_3_6_7_1_2188 3 126 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 126 247 (accept_3_3 2 126 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 126 247 (Polychromatic418967fa.accept_4_1_2_3_1_9 1
  126 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 126
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 123 125 247 (Eq.refl Bool.true) (allA_of_3_1 123 125 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ 124 247 (allA_succ_of_accept 123 124 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 123 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 124 247 (accept_3_3 122 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 124 247 (Polychromatic418967fa.accept_10_1_4_7_1_374 121 124
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 124 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 120 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 119 124 247 (accept_3_3 119 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  118 124 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 118 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 117 124 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 117 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 124 247 (accept_3_3 116 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 115 124 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 115 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 124 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 114 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 124 247 (accept_3_3 113 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  112 124 247 (Polychromatic418967fa.accept_10_2_4_7_1_352 112 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 124 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 111 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 124 247 (accept_3_3 110 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 109 124 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 109 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 124 247
  (Polychromatic418967fa.accept_7_3_5_2_1_17 108 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 124 247 (accept_3_3 107 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 124 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 106 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 124 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 105 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 124 247 (accept_3_3 104 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 103 124 247 (Polychromatic418967fa.accept_10_3_4_7_1_353 103 124 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 124 247
  (Polychromatic418967fa.accept_7_4_5_2_1_243 102 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 124 247 (accept_3_3 101 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 124 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 100 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 124 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 99 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 124 247 (accept_3_3 98 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 97 124 247 (Polychromatic418967fa.accept_17_12_5_9_1_6372 97 124 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 124 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 96 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 124 247 (accept_3_3 95 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 124 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 94 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 124 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 93 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 124 247 (accept_3_3 92 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 124 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 91 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 124 247
  (Polychromatic418967fa.accept_25_15_24_22_1_14820 90 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 124 247 (accept_3_3 89 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 124 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 88 124 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 124 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 87 124 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 124 247 (accept_3_3 86 124 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 124 247 (Polychromatic418967fa.accept_11_8_3_5_1_355
  85 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 124 247
  (Polychromatic418967fa.accept_9_3_7_4_1_53 84 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 124 247 (accept_3_3 83 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 124 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 82 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 124 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 81 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 124 247 (accept_3_3 80 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 124 247 (Polychromatic418967fa.accept_22_13_14_5_1_5370 79 124 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 124 247
  (Polychromatic418967fa.accept_9_6_7_4_1_212 78 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 124 247 (accept_3_3 77 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 124 247 (Polychromatic418967fa.accept_21_13_19_16_1_721 76 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 124 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 75 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 124 247 (accept_3_3 74 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 124 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 73 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 124 247
  (Polychromatic418967fa.accept_10_2_4_7_1_352 72 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 124 247 (accept_3_3 71 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 124 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 70 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 124 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 69 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 124 247 (accept_3_3 68 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 124 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 67 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 124 247
  (Polychromatic418967fa.accept_7_3_5_2_1_17 66 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 124 247 (accept_3_3 65 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 124 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 64 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 124 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 63 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 124 247 (accept_3_3 62 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 124 247 (Polychromatic418967fa.accept_10_1_4_7_1_374 61 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 124 247
  (Polychromatic418967fa.accept_7_4_5_2_1_243 60 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 124 247 (accept_3_3 59 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 124 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 58 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 124 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 57 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 124 247 (accept_3_3 56 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 124 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 55 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 124 247
  (Polychromatic418967fa.accept_23_8_9_17_1_14827 54 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 124 247 (accept_3_3 53 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 124 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 52 124 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 124 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 51 124 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 124 247 (accept_3_3 50 124 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 124 247
  (Polychromatic418967fa.accept_14_7_12_9_1_2926 49 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 124 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 48 124 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 124 247 (accept_3_3 47 124 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 124 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 46 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 124 247 (Polychromatic418967fa.accept_6_3_4_1_1_8 45
  124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 124 247 (accept_3_3 44
  124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 124 247
  (Polychromatic418967fa.accept_8_3_4_7_1_475 43 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 124 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 42 124 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 124 247 (accept_3_3 41 124 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 124 247 (Polychromatic418967fa.accept_15_10_4_7_1_3127 40 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 124 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 124 247 (accept_3_3 38 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 124 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 37 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 124 247 (Polychromatic418967fa.accept_16_4_12_7_1_4475 36 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 124 247 (accept_3_3 35 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 124 247 (Polychromatic418967fa.accept_12_10_4_7_1_948 34 124
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 124 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 124 247 (accept_3_3 32 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 124 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 31 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 124 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 30 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 124 247 (accept_3_3 29 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 124 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 28 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 124 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 124 247 (accept_3_3 26 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 124 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 25 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 124 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 24 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 124 247 (accept_3_3 23 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 124 247 (Polychromatic418967fa.accept_10_2_4_7_1_352 22 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 124 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 124 247 (accept_3_3 20 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 124 247 (Polychromatic418967fa.accept_8_3_4_7_1_475 19 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 124 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 18 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 124 247 (accept_3_3 17 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 124 247 (Polychromatic418967fa.accept_22_16_14_5_1_14911 16 124 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 124 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 124 247 (accept_3_3 14 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 124 247 (Polychromatic418967fa.accept_10_3_4_7_1_353 13 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 124 247 (Polychromatic418967fa.accept_9_3_7_4_1_53 12 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 124 247 (accept_3_3 11 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 124 247 (Polychromatic418967fa.accept_7_3_5_2_1_17 10 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 124 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 124 247 (accept_3_3 8 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  124 247 (Polychromatic418967fa.accept_14_7_12_9_1_2926 7 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 124 247 (Polychromatic418967fa.accept_9_6_7_4_1_212 6 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 124 247 (accept_3_3 5 124 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 124 247 (Polychromatic418967fa.accept_7_4_5_2_1_243 4 124 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 124 247
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 124 247 (accept_3_3 2 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  124 247 (Polychromatic418967fa.accept_9_1_7_4_1_52 1 124 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 124
  247))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 123 247 (allA_succ_of_accept 122 123 247 (accept_3_3 122 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 121 123 247 (Polychromatic418967fa.accept_17_2_4_9_1_2791 121 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 123 247 (Polychromatic418967fa.accept_9_3_6_4_1_210
  120 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 123 247 (accept_3_3
  119 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 123 247
  (Polychromatic418967fa.accept_6_4_3_1_1_57 118 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 117 123 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 117 123 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 123 247 (accept_3_3 116 123 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 115 123 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 115 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 123 247
  (Polychromatic418967fa.accept_10_4_3_7_1_1110 114 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 123 247 (accept_3_3 113 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  112 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 112 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 123 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 111 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 123 247 (accept_3_3 110 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 123 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 109 123
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 123 247
  (Polychromatic418967fa.accept_8_4_3_7_1_491 108 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 123 247 (accept_3_3 107 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 106 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 123 247 (Polychromatic418967fa.accept_10_5_3_7_1_1108 105 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 123 247 (accept_3_3 104 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 123 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 103 123
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 123 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 102 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 123 247 (accept_3_3 101 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 100 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 123 247 (Polychromatic418967fa.accept_16_3_11_7_1_770 99 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 123 247 (accept_3_3 98 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 123 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 97 123 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 123 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 96 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 123 247 (accept_3_3 95 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 94 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 123 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 93 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 123 247 (accept_3_3 92 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 123 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 91 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 123 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 90 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 123 247 (accept_3_3 89 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 123 247 (Polychromatic418967fa.accept_15_12_3_7_1_4123 87 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 123 247 (accept_3_3 86 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 123 247 (Polychromatic418967fa.accept_10_5_3_7_1_1108 85 123
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 123 247
  (Polychromatic418967fa.accept_8_4_3_7_1_491 84 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 123 247 (accept_3_3 83 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 82 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 123 247 (Polychromatic418967fa.accept_12_9_3_7_1_924 81 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 123 247 (accept_3_3 80 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 123 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 79 123 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 123 247
  (Polychromatic418967fa.accept_21_15_18_16_1_2942 78 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 123 247 (accept_3_3 77 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 123 247 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 123 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 75 123 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 123 247 (accept_3_3 74 123 247
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 123 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 73
  123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 123 247
  (Polychromatic418967fa.accept_14_2_11_9_1_2925 72 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 123 247 (accept_3_3 71 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 70 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 123 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 69 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 123 247 (accept_3_3 68 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 123 247 (Polychromatic418967fa.accept_16_3_11_7_1_770 67 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 123 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 66 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 123 247 (accept_3_3 65 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 123 247 (Polychromatic418967fa.accept_11_8_2_5_1_1769 63 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 123 247 (accept_3_3 62 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 123 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 61 123 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 123 247
  (Polychromatic418967fa.accept_8_4_3_7_1_491 60 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 123 247 (accept_3_3 59 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 123 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 57 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 123 247 (accept_3_3 56 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 123 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 55 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 123 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 54 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 123 247 (accept_3_3 53 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 123 247 (Polychromatic418967fa.accept_16_3_11_7_1_770 51 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 123 247 (accept_3_3 50 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 123 247 (Polychromatic418967fa.accept_15_4_3_7_1_713 49 123
  247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 123 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 48 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 123 247 (accept_3_3 47 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 123 247 (Polychromatic418967fa.accept_10_5_3_7_1_1108 45 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 123 247 (accept_3_3 44 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 123 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 43 123 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 123 247
  (Polychromatic418967fa.accept_15_12_3_7_1_4123 42 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 123 247 (accept_3_3 41 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 123 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 39 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 123 247 (accept_3_3 38 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 123 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 37 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 123 247
  (Polychromatic418967fa.accept_8_4_3_7_1_491 36 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 123 247 (accept_3_3 35 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 123 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 33 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 123 247 (accept_3_3 32 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 123 247 (Polychromatic418967fa.accept_16_15_11_7_1_6951 31 123 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 123 247
  (Polychromatic418967fa.accept_9_3_6_4_1_210 30 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 123 247 (accept_3_3 29 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 123 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 27 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 123 247 (accept_3_3 26 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 123 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 25 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 123 247
  (Polychromatic418967fa.accept_10_4_3_7_1_1110 24 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 123 247 (accept_3_3 23 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 123 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 21 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 123 247 (accept_3_3 20 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 123 247 (Polychromatic418967fa.accept_7_5_4_2_1_235 19 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 123 247
  (Polychromatic418967fa.accept_16_2_11_7_1_2352 18 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 123 247 (accept_3_3 17 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 123 247 (Polychromatic418967fa.accept_10_5_3_7_1_1108 15 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 123 247 (accept_3_3 14 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 123 247 (Polychromatic418967fa.accept_7_6_4_2_1_236 13 123 247
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 123 247
  (Polychromatic418967fa.accept_7_5_4_2_1_235 12 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 123 247 (accept_3_3 11 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 123 247 (Polychromatic418967fa.accept_12_9_3_7_1_924 9 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 123 247 (accept_3_3 8 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 123 247 (Polychromatic418967fa.accept_9_7_6_4_1_483 7 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 123 247
  (Polychromatic418967fa.accept_7_6_4_2_1_236 6 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 123 247 (accept_3_3 5 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  123 247 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 123 247 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 123 247 (Polychromatic418967fa.accept_9_3_6_4_1_210 3 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 123 247 (accept_3_3 2 123 247 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 123 247 (Polychromatic418967fa.accept_9_1_6_4_1_49 1 123 247 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 123
  247)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (Polychromatic418967fa.branch_247_segment_000)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


