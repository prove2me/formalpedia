-- Prove2me | Definitions.hex_c5.hex_b6.Def_Polychromatic418967fa_Branch257_Segment001
-- name    : Polychromatic418967fa_Branch257_Segment001
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:46:30.973208+00:00
-- url     : https://prove2.me/theorems/c5b66544-e93f-4fac-b03a-c06bee31be1d
-- title:
--   Polychromatic branch proof segment
-- statement:
--   Checked segment of the pinned Polychromatic branch proof. Kernel types, definition values and allowed axioms match the original proof.
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/FourThree/Compute.lean

import Definitions.hex_c1.hex_a3.Def_Polychromatic418967fa_Helpers016
import Definitions.hex_92.hex_f4.Def_Polychromatic418967fa_Branch257_Segment000
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.defProp false

def Polychromatic418967fa.branch_257_segment_001 : allB 200 257 :=
  allB_succ' 59 199 257 (Eq.refl Bool.true) (allA_of_3_0 59 199 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ'
  60 198 257 (Eq.refl Bool.true) (allA_succ_of_accept 59 198 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 198 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 198 257 (accept_3_2 58 198 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 198 257
  (Polychromatic418967fa.accept_15_12_3_2_1_2756 57 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 198 257 (Polychromatic418967fa.accept_19_18_8_10_1_7489 56 198 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 198 257 (accept_3_2 55 198 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 198 257 (Polychromatic418967fa.accept_13_2_3_10_1_658 54 198 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 198 257
  (Polychromatic418967fa.accept_7_4_2_5_1_527 53 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 198 257 (accept_3_2 52 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 198 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 198 257 (Polychromatic418967fa.accept_13_11_3_10_1_4374 50 198 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 198 257 (accept_3_2 49 198 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 198 257 (Polychromatic418967fa.accept_23_2_14_4_1_15700 48 198
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 198 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 198 257 (accept_3_2 46 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 198 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 45 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 198 257 (Polychromatic418967fa.accept_15_14_3_2_1_2811 44 198 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 198 257 (accept_3_2 43 198 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 198 257 (Polychromatic418967fa.accept_15_12_3_2_1_2756 42 198
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 198 257
  (Polychromatic418967fa.accept_13_2_3_10_1_658 41 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 198 257 (accept_3_2 40 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 198 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 198 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 38 198 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 198 257 (accept_3_2 37 198 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 198 257 (Polychromatic418967fa.accept_19_17_8_10_1_7457 36 198 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 198 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 198 257 (accept_3_2 34 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 198 257 (Polychromatic418967fa.accept_13_7_3_10_1_656 33 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 198 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 32 198 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 198 257 (accept_3_2 31 198 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 198 257 (Polychromatic418967fa.accept_19_11_8_10_1_8901 30 198 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 198 257
  (Polychromatic418967fa.accept_10_9_8_7_1_714 29 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 198 257 (accept_3_2 28 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 198 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 198 257 (Polychromatic418967fa.accept_17_9_11_2_1_5894 26 198 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 198 257 (accept_3_2 25 198 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 198 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 24 198 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 198 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 198 257 (accept_3_2 22 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 198 257 (Polychromatic418967fa.accept_14_7_2_5_1_4528 21 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 198 257 (Polychromatic418967fa.accept_13_7_3_10_1_656 20 198 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 198 257 (accept_3_2 19 198 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 198 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 18 198 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 198 257
  (Polychromatic418967fa.accept_7_3_2_5_1_147 17 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 198 257 (accept_3_2 16 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 198 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 198 257 (Polychromatic418967fa.accept_15_14_3_2_1_2811 14 198 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 198 257 (accept_3_2 13 198 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 198 257 (Polychromatic418967fa.accept_15_12_3_2_1_2756 12 198
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 198 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 11 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 198 257 (accept_3_2 10 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  198 257 (Polychromatic418967fa.accept_10_9_8_7_1_714 9 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 198 257 (Polychromatic418967fa.accept_17_8_11_2_1_3415 8 198 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 198 257 (accept_3_2 7 198 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 198 257 (Polychromatic418967fa.accept_13_6_3_10_1_698 6 198 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 198 257
  (Polychromatic418967fa.accept_10_5_8_7_1_2174 5 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 198 257 (accept_3_2 4 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  198 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 198 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 198 257 (Polychromatic418967fa.accept_13_2_3_10_1_658 2 198 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 198 257 (accept_3_2 1 198 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 198 257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 61 197
  257 (Eq.refl Bool.true) (allA_succ_of_accept 60 197 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 60 197 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 197 257
  (Polychromatic418967fa.accept_7_3_1_5_1_44 59 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 197 257 (accept_3_2 58 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 197 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 57 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 197 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 56 197 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 197 257 (accept_3_2 55 197 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 197 257 (Polychromatic418967fa.accept_16_6_5_1_1_7761 54 197 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 197 257
  (Polychromatic418967fa.accept_7_4_1_5_1_540 53 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 197 257 (accept_3_2 52 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 197 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 51 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 197 257 (Polychromatic418967fa.accept_13_11_2_10_1_4399 50 197 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 197 257 (accept_3_2 49 197 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 197 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 48 197 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 197 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 47 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 197 257 (accept_3_2 46 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 197 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 45 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 197 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 44 197 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 197 257 (accept_3_2 43 197 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 197 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 42 197 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 197 257
  (Polychromatic418967fa.accept_7_6_1_5_1_322 41 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 197 257 (accept_3_2 40 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 197 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 39 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 197 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 38 197 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 197 257 (accept_3_2 37 197 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 197 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 36 197 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 197 257
  (Polychromatic418967fa.accept_19_16_7_10_1_7456 35 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 197 257 (accept_3_2 34 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 197 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 33 197 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 197 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 32 197 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 197 257 (accept_3_2 31 197 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 197 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 30
  197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 197 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 29 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 197 257 (accept_3_2 28 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 197 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 27 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 197 257 (Polychromatic418967fa.accept_18_8_17_5_1_9273 26 197 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 197 257 (accept_3_2 25 197 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 197 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 24 197 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 197 257
  (Polychromatic418967fa.accept_21_2_8_5_1_5057 23 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 197 257 (accept_3_2 22 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 197 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 21 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 197 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 20 197 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 197 257 (accept_3_2 19 197 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 197 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 18 197 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 197 257
  (Polychromatic418967fa.accept_7_3_1_5_1_44 17 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 197 257 (accept_3_2 16 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 197 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 15 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 197 257 (Polychromatic418967fa.accept_19_14_7_10_1_11670 14 197 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 197 257 (accept_3_2 13 197 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 197 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 12 197 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 197 257
  (Polychromatic418967fa.accept_7_4_1_5_1_540 11 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 197 257 (accept_3_2 10 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  197 257 (Polychromatic418967fa.accept_16_9_5_1_1_1259 9 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 197 257 (Polychromatic418967fa.accept_13_8_2_10_1_652 8 197 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 197 257 (accept_3_2 7 197 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 197 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 6 197 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 197 257
  (Polychromatic418967fa.accept_11_5_10_4_1_1157 5 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 197 257 (accept_3_2 4 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  197 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 3 197 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 197 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 2 197 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 197 257 (accept_3_2 1 197 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 197 257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 62 196
  257 (Eq.refl Bool.true) (allA_of_3_0 62 196 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 63 195 257
  (Eq.refl Bool.true) (allA_succ_of_accept 62 195 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 195 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 195 257 (accept_3_2 61 195 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 195 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 60 195 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 195 257
  (Polychromatic418967fa.accept_19_2_5_10_1_4608 59 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 195 257 (accept_3_2 58 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 195 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 57 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 195 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 56 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 195 257 (accept_3_2 55 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 195 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 195 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 195 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 53 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 195 257 (accept_3_2 52 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 195 257 (Polychromatic418967fa.accept_11_7_8_4_1_718 51 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 195 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 195 257 (accept_3_2 49 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 195 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 48 195 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 195 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 47 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 195 257 (accept_3_2 46 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 195 257 (Polychromatic418967fa.accept_11_1_8_4_1_717 45 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 195 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 44 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 195 257 (accept_3_2 43 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 195 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 195 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 195 257
  (Polychromatic418967fa.accept_19_3_5_10_1_6033 41 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 195 257 (accept_3_2 40 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 195 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 39 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 195 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 195 257 (accept_3_2 37 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 195 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 36 195 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 195 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 35 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 195 257 (accept_3_2 34 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 195 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 33 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 195 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 32 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 195 257 (accept_3_2 31 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 195 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 195 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 195 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 29 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 195 257 (accept_3_2 28 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 195 257 (Polychromatic418967fa.accept_17_10_8_2_1_8411 27 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 195 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 195 257 (accept_3_2 25 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 195 257 (Polychromatic418967fa.accept_18_6_15_5_1_6563 24 195 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 195 257
  (Polychromatic418967fa.accept_10_3_5_7_1_330 23 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 195 257 (accept_3_2 22 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 195 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 21 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 195 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 20 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 195 257 (accept_3_2 19 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 195 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 195 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 195 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 17 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 195 257 (accept_3_2 16 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 195 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 15 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 195 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 14 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 195 257 (accept_3_2 13 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 195 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 12 195 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 195 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 11 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 195 257 (accept_3_2 10 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  195 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 9 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 195 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 8 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 195 257 (accept_3_2 7 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 195 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 195 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 195 257
  (Polychromatic418967fa.accept_20_5_15_17_1_7077 5 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 195 257 (accept_3_2 4 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  195 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 3 195 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 195 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 195 257 (accept_3_2 1 195 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 195 257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 64
  194 257 (Eq.refl Bool.true) (allA_succ_of_accept 63 194 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 194 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 194 257
  (Polychromatic418967fa.accept_10_2_4_7_1_352 62 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 194 257 (accept_3_2 61 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 194 257 (Polychromatic418967fa.accept_13_8_12_10_1_4414 60 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 194 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 194 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 194 257 (accept_3_2 58 194 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 194 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 194 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 194 257
  (Polychromatic418967fa.accept_12_8_2_5_1_844 56 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 194 257 (accept_3_2 55 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 194 257 (Polychromatic418967fa.accept_13_2_12_10_1_2649 54 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 194 257 (Polychromatic418967fa.accept_10_3_4_7_1_353 53 194 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 194 257 (accept_3_2 52 194 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 194 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 194 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 194 257
  (Polychromatic418967fa.accept_13_11_12_10_1_2652 50 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 194 257 (accept_3_2 49 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 194 257 (Polychromatic418967fa.accept_13_9_12_10_1_242 48 194 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 194 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 194 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 194 257 (accept_3_2 46 194 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 194 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 45
  194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 194 257
  (Polychromatic418967fa.accept_12_8_2_5_1_844 44 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 194 257 (accept_3_2 43 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 194 257 (Polychromatic418967fa.accept_10_2_4_7_1_352 42 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 194 257 (Polychromatic418967fa.accept_10_1_4_7_1_374 41 194 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 194 257 (accept_3_2 40 194 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 194 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 194 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 194 257
  (Polychromatic418967fa.accept_14_10_12_5_1_3466 38 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 194 257 (accept_3_2 37 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 194 257 (Polychromatic418967fa.accept_11_3_7_4_1_1133 36 194 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 194 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 194 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 194 257 (accept_3_2 34 194 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 194 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 33
  194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 194 257
  (Polychromatic418967fa.accept_10_2_4_7_1_352 32 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 194 257 (accept_3_2 31 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 194 257 (Polychromatic418967fa.accept_11_8_7_4_1_3011 30 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 194 257 (Polychromatic418967fa.accept_17_12_7_2_1_4561 29 194 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 194 257 (accept_3_2 28 194 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 194 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 194 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 194 257
  (Polychromatic418967fa.accept_17_9_7_2_1_2347 26 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 194 257 (accept_3_2 25 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 194 257 (Polychromatic418967fa.accept_13_11_12_10_1_2652 24 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 23 194 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 23 194 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 194 257 (accept_3_2 22 194 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 194 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 194 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 194 257
  (Polychromatic418967fa.accept_12_8_2_5_1_844 20 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 194 257 (accept_3_2 19 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 194 257 (Polychromatic418967fa.accept_15_3_14_2_1_1888 18 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 194 257 (Polychromatic418967fa.accept_14_3_12_5_1_153 17 194 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 194 257 (accept_3_2 16 194 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 194 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 194 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 194 257
  (Polychromatic418967fa.accept_11_3_7_4_1_1133 14 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 194 257 (accept_3_2 13 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 194 257 (Polychromatic418967fa.accept_10_2_4_7_1_352 12 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 194 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 194 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 194 257 (accept_3_2 10 194 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 194 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 194 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 194 257
  (Polychromatic418967fa.accept_11_8_7_4_1_3011 8 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 194 257 (accept_3_2 7 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  194 257 (Polychromatic418967fa.accept_13_6_12_10_1_690 6 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 194 257 (Polychromatic418967fa.accept_15_5_14_2_1_1876 5 194 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 194 257 (accept_3_2 4 194 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 194 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 194 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 194 257
  (Polychromatic418967fa.accept_10_2_4_7_1_352 2 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 194 257 (accept_3_2 1 194 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 194
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 65 193 257 (Eq.refl Bool.true)
  (allA_of_3_0 65 193 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 66 192 257 (Eq.refl Bool.true)
  (allA_succ_of_accept 65 192 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 65 192 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 192 257 (accept_3_2 64 192 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 192 257 (Polychromatic418967fa.accept_15_3_12_2_1_507 63 192 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 192 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 62 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 192 257 (accept_3_2 61 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 192 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 60 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 192 257 (Polychromatic418967fa.accept_10_9_2_7_1_1096 59 192 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 192 257 (accept_3_2 58 192 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 192 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 57 192 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 192 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 56 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 192 257 (accept_3_2 55 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 192 257 (Polychromatic418967fa.accept_10_4_2_7_1_373 54 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 192 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 53 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 192 257 (accept_3_2 52 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 192 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 51 192 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 192 257
  (Polychromatic418967fa.accept_7_1_3_5_1_33 50 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 192 257 (accept_3_2 49 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 192 257 (Polychromatic418967fa.accept_15_3_12_2_1_507 48 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 192 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 47 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 192 257 (accept_3_2 46 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 192 257 (Polychromatic418967fa.accept_10_5_2_7_1_345 45 192 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 192 257
  (Polychromatic418967fa.accept_7_2_3_5_1_34 44 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 192 257 (accept_3_2 43 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 192 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 42 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 192 257 (Polychromatic418967fa.accept_22_19_16_15_1_15699 41 192 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 192 257 (accept_3_2 40 192 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 192 257 (Polychromatic418967fa.accept_10_9_2_7_1_1096 39 192
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 192 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 38 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 192 257 (accept_3_2 37 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 192 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 36 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 192 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 35 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 192 257 (accept_3_2 34 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 192 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 33 192 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 192 257
  (Polychromatic418967fa.accept_11_10_5_4_1_711 32 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 192 257 (accept_3_2 31 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 192 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 30 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 192 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 29 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 192 257 (accept_3_2 28 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 192 257 (Polychromatic418967fa.accept_18_9_12_5_1_864 27 192 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 192 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 26 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 192 257 (accept_3_2 25 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 192 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 24 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 192 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 23 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 192 257 (accept_3_2 22 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 192 257 (Polychromatic418967fa.accept_11_10_5_4_1_711 21 192 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 192 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 20 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 192 257 (accept_3_2 19 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 192 257 (Polychromatic418967fa.accept_15_3_12_2_1_507 18 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 192 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 17 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 192 257 (accept_3_2 16 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 192 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 15 192 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 192 257
  (Polychromatic418967fa.accept_10_4_2_7_1_373 14 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 192 257 (accept_3_2 13 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 192 257 (Polychromatic418967fa.accept_14_12_10_5_1_2712 12 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 192 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 11 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 192 257 (accept_3_2 10 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 192 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 9 192 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 192 257
  (Polychromatic418967fa.accept_7_1_3_5_1_33 8 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 192 257 (accept_3_2 7 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  192 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 6 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 192 257 (Polychromatic418967fa.accept_10_5_2_7_1_345 5 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 192 257 (accept_3_2 4 192 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 192 257 (Polychromatic418967fa.accept_15_3_12_2_1_507 3 192 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 192 257
  (Polychromatic418967fa.accept_7_2_3_5_1_34 2 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 192 257 (accept_3_2 1 192 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 192
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 67 191 257 (Eq.refl Bool.true)
  (allA_succ_of_accept 66 191 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 191 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 191 257 (Polychromatic418967fa.accept_15_5_11_2_1_1095 65 191
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 191 257 (accept_3_2 64 191
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 191 257
  (Polychromatic418967fa.accept_14_7_9_5_1_529 63 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 191 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 191 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 191 257 (accept_3_2 61 191 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 191 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 60 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 191 257 (Polychromatic418967fa.accept_7_3_2_5_1_147
  59 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 191 257 (accept_3_2 58
  191 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 191 257
  (Polychromatic418967fa.accept_9_3_2_5_1_234 57 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 191 257 (Polychromatic418967fa.accept_10_6_1_7_1_342 56 191 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 191 257 (accept_3_2 55 191 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 191 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 191 257 (Polychromatic418967fa.accept_7_4_2_5_1_527
  53 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 191 257 (accept_3_2 52
  191 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 191 257
  (Polychromatic418967fa.accept_9_6_2_5_1_506 51 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 191 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 191 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 191 257 (accept_3_2 49 191 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 191 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 48 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 191 257
  (Polychromatic418967fa.accept_19_9_1_10_1_4606 47 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 191 257 (accept_3_2 46 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 191 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 45 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 191 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 44 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 191 257 (accept_3_2 43 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 191 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 191 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 191 257
  (Polychromatic418967fa.accept_19_3_1_10_1_2193 41 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 191 257 (accept_3_2 40 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 191 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 39 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 191 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 191 257 (accept_3_2 37 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 191 257 (Polychromatic418967fa.accept_10_6_1_7_1_342 36 191 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 191 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 35 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 191 257 (accept_3_2 34 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 191 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 33 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 191 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 32 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 191 257 (accept_3_2 31 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 191 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 191 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 191 257
  (Polychromatic418967fa.accept_17_12_4_2_1_7116 29 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 191 257 (accept_3_2 28 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 191 257 (Polychromatic418967fa.accept_13_1_9_10_1_625 27 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 191 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 191 257 (accept_3_2 25 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 191 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 24 191 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 191 257
  (Polychromatic418967fa.accept_17_6_4_2_1_5889 23 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 191 257 (accept_3_2 22 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 191 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 21 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 191 257 (Polychromatic418967fa.accept_15_5_11_2_1_1095 20 191 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 191 257 (accept_3_2 19 191 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 191 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 191 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 191 257
  (Polychromatic418967fa.accept_7_3_2_5_1_147 17 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 191 257 (accept_3_2 16 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 191 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 15 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 191 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 14 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 191 257 (accept_3_2 13 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 191 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 12 191 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 191 257
  (Polychromatic418967fa.accept_7_4_2_5_1_527 11 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 191 257 (accept_3_2 10 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  191 257 (Polychromatic418967fa.accept_15_9_11_2_1_1882 9 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 191 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 8 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 191 257 (accept_3_2 7 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 191 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 191 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 191 257
  (Polychromatic418967fa.accept_15_5_11_2_1_1095 5 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 191 257 (accept_3_2 4 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  191 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 3 191 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 191 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 191 257 (accept_3_2 1 191 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 191 257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  68 190 257 (Eq.refl Bool.true) (allA_of_3_0 68 190 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 69 189 257
  (Eq.refl Bool.true) (allA_succ_of_accept 68 189 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 68 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 189 257 (accept_3_2 67 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 189 257 (Polychromatic418967fa.accept_18_12_9_5_1_2771 66 189
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 189 257
  (Polychromatic418967fa.accept_14_9_7_5_1_1105 65 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 189 257 (accept_3_2 64 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 189 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 63 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 189 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 62 189 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 189 257 (accept_3_2 61 189 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 189 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 60 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 189 257
  (Polychromatic418967fa.accept_19_2_18_10_1_7366 59 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 189 257 (accept_3_2 58 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 189 257 (Polychromatic418967fa.accept_16_9_13_1_1_3069 57 189 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 189 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 56 189 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 189 257 (accept_3_2 55 189 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 189 257
  (Polychromatic418967fa.accept_14_12_7_5_1_1107 54 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 189 257 (Polychromatic418967fa.accept_11_9_2_4_1_707 53 189 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 189 257 (accept_3_2 52 189 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 189 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 51 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 189 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 50 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 189 257 (accept_3_2 49 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 189 257 (Polychromatic418967fa.accept_10_8_9_7_1_1118 48 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 189 257 (Polychromatic418967fa.accept_13_8_7_10_1_4362 47 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 189 257 (accept_3_2 46 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 189 257 (Polychromatic418967fa.accept_19_7_18_10_1_1147 45 189
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 189 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 44 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 189 257 (accept_3_2 43 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 189 257 (Polychromatic418967fa.accept_10_2_9_7_1_720 42 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 189 257 (Polychromatic418967fa.accept_15_11_9_2_1_4780 41 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 189 257 (accept_3_2 40 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 189 257 (Polychromatic418967fa.accept_11_6_2_4_1_1703 39 189
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 189 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 38 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 189 257 (accept_3_2 37 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 189 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 36 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 189 257 (Polychromatic418967fa.accept_16_3_13_1_1_1206 35 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 189 257 (accept_3_2 34 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 189 257 (Polychromatic418967fa.accept_18_15_9_5_1_3934 33 189
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 189 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 32 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 189 257 (accept_3_2 31 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 189 257 (Polychromatic418967fa.accept_13_4_7_10_1_1200 30 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 189 257 (Polychromatic418967fa.accept_13_3_7_10_1_668 29 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 189 257 (accept_3_2 28 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 189 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 27 189
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 189 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 26 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 189 257 (accept_3_2 25 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 189 257 (Polychromatic418967fa.accept_19_5_18_10_1_4604 24 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 189 257 (Polychromatic418967fa.accept_14_9_7_5_1_1105 23 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 189 257 (accept_3_2 22 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 189 257 (Polychromatic418967fa.accept_13_8_7_10_1_4362 21 189
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 189 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 20 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 189 257 (accept_3_2 19 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 189 257 (Polychromatic418967fa.accept_10_8_9_7_1_1118 18 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 189 257 (Polychromatic418967fa.accept_11_6_2_4_1_1703 17 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 189 257 (accept_3_2 16 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 189 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 15 189
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 189 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 14 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 189 257 (accept_3_2 13 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 189 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 12 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 189 257 (Polychromatic418967fa.accept_15_11_9_2_1_4780 11 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 189 257 (accept_3_2 10 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 189 257 (Polychromatic418967fa.accept_11_9_2_4_1_707 9 189 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 189 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 8 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 189 257 (accept_3_2 7 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  189 257 (Polychromatic418967fa.accept_11_6_2_4_1_1703 6 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 189 257 (Polychromatic418967fa.accept_16_5_13_1_1_2084 5 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 189 257 (accept_3_2 4 189 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 189 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 3 189 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 189 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 2 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 189 257 (accept_3_2 1 189 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 189
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 70 188 257 (Eq.refl Bool.true)
  (allA_succ_of_accept 69 188 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 188 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 188 257 (Polychromatic418967fa.accept_13_3_6_10_1_2658 68 188
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 188 257 (accept_3_2 67 188
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 188 257
  (Polychromatic418967fa.accept_9_3_8_5_1_65 66 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 188 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 65 188 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 188 257 (accept_3_2 64 188 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 188 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 63 188 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 188 257 (Polychromatic418967fa.accept_12_2_8_5_1_408
  62 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 188 257 (accept_3_2 61
  188 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 188 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 60 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 188 257 (Polychromatic418967fa.accept_10_9_8_7_1_714 59 188 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 188 257 (accept_3_2 58 188 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 188 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 188 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 188 257 (Polychromatic418967fa.accept_9_2_8_5_1_228
  56 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 188 257 (accept_3_2 55
  188 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 188 257
  (Polychromatic418967fa.accept_13_2_6_10_1_2703 54 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 188 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 53 188 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 188 257 (accept_3_2 52 188 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 188 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 51 188 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 188 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 50
  188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 188 257 (accept_3_2 49
  188 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 188 257
  (Polychromatic418967fa.accept_9_3_8_5_1_65 48 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 188 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 47 188 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 188 257 (accept_3_2 46 188 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 188 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 188 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 188 257
  (Polychromatic418967fa.accept_13_5_6_10_1_2659 44 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 188 257 (accept_3_2 43 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 188 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 42 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 188 257 (Polychromatic418967fa.accept_11_8_1_4_1_2318 41 188 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 188 257 (accept_3_2 40 188 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 188 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 39 188 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 188 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 38 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 188 257 (accept_3_2 37 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 188 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 36 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 188 257 (Polychromatic418967fa.accept_10_5_8_7_1_2174 35 188 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 188 257 (accept_3_2 34 188 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 188 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 188 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 188 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 32 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 188 257 (accept_3_2 31 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 188 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 30 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 188 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 29 188 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 188 257 (accept_3_2 28 188 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 188 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 27 188 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 188 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 26 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 188 257 (accept_3_2 25 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 188 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 24 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 188 257 (Polychromatic418967fa.accept_17_6_1_2_1_10823 23 188 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 188 257 (accept_3_2 22 188 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 188 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 188 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 188 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 20 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 188 257 (accept_3_2 19 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 188 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 18 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 188 257 (Polychromatic418967fa.accept_13_4_6_10_1_1199 17 188 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 188 257 (accept_3_2 16 188 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 188 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 15 188 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 188 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 14 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 188 257 (accept_3_2 13 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 188 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 12 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 188 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 11 188 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 188 257 (accept_3_2 10 188 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 188 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 188 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 188 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 8 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 188 257 (accept_3_2 7 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  188 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 6 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 188 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 5 188 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 188 257 (accept_3_2 4 188 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 188 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 3 188 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 188 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 2 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 188 257 (accept_3_2 1 188 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 188
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 71 187 257 (Eq.refl Bool.true)
  (allA_of_3_0 71 187 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 72 186 257 (Eq.refl Bool.true)
  (allA_succ_of_accept 71 186 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 186 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 186 257 (accept_3_2 70 186 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 186 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 69 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 186 257 (Polychromatic418967fa.accept_15_8_6_2_1_1128
  68 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 186 257 (accept_3_2 67
  186 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 186 257
  (Polychromatic418967fa.accept_9_3_6_5_1_63 66 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 186 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 65 186 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 186 257 (accept_3_2 64 186 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 186 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 186 257 (Polychromatic418967fa.accept_7_6_4_5_1_314
  62 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 186 257 (accept_3_2 61
  186 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 186 257
  (Polychromatic418967fa.accept_11_5_10_4_1_1157 60 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 186 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 186 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 186 257 (accept_3_2 58 186 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 186 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 57 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 186 257 (Polychromatic418967fa.accept_9_2_6_5_1_227
  56 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 186 257 (accept_3_2 55
  186 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 186 257
  (Polychromatic418967fa.accept_21_12_18_5_1_14149 54 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 186 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 53 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 186 257 (accept_3_2 52 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 186 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 186 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 186 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 50 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 186 257 (accept_3_2 49 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 186 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 48 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 186 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 186 257 (accept_3_2 46 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 186 257 (Polychromatic418967fa.accept_13_6_4_10_1_660 45 186 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 186 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 44 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 186 257 (accept_3_2 43 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 186 257 (Polychromatic418967fa.accept_15_12_6_2_1_2760 42 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 186 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 41 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 186 257 (accept_3_2 40 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 186 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 186 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 186 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 38 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 186 257 (accept_3_2 37 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 186 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 36 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 186 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 186 257 (accept_3_2 34 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 186 257 (Polychromatic418967fa.accept_10_3_6_7_1_2188 33 186 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 186 257
  (Polychromatic418967fa.accept_13_6_4_10_1_660 32 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 186 257 (accept_3_2 31 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 186 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 30 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 186 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 29 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 186 257 (accept_3_2 28 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 186 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 186 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 186 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 26 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 186 257 (accept_3_2 25 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 186 257 (Polychromatic418967fa.accept_13_11_4_10_1_3440 24 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 186 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 23 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 186 257 (accept_3_2 22 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 186 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 21 186 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 186 257
  (Polychromatic418967fa.accept_7_6_4_5_1_314 20 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 186 257 (accept_3_2 19 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 186 257 (Polychromatic418967fa.accept_13_5_4_10_1_1244 18 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 186 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 17 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 186 257 (accept_3_2 16 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 186 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 186 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 186 257
  (Polychromatic418967fa.accept_13_1_4_10_1_622 14 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 186 257 (accept_3_2 13 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 186 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 12 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 186 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 186 257 (accept_3_2 10 186 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 186 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 9 186 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 186 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 8 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 186 257 (accept_3_2 7 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  186 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 6 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 186 257 (Polychromatic418967fa.accept_11_5_10_4_1_1157 5 186 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 186 257 (accept_3_2 4 186 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 186 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 186 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 186 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 2 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 186 257 (accept_3_2 1 186 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 186
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 73 185 257 (Eq.refl Bool.true)
  (allA_succ_of_accept 72 185 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 72 185 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 185 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 71 185 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 185 257 (accept_3_2 70 185 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 185 257 (Polychromatic418967fa.accept_16_5_9_1_1_2070
  69 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 185 257
  (Polychromatic418967fa.accept_10_8_5_7_1_358 68 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 185 257 (accept_3_2 67 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 185 257 (Polychromatic418967fa.accept_16_2_9_1_1_6404 66 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 185 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 65 185 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 185 257 (accept_3_2 64 185 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 185 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 63 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 185 257
  (Polychromatic418967fa.accept_10_2_5_7_1_1124 62 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 185 257 (accept_3_2 61 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 185 257 (Polychromatic418967fa.accept_22_16_9_15_1_15698 60 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 59 185 257 (Polychromatic418967fa.accept_13_7_3_10_1_656 59 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 185 257 (accept_3_2 58 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 185 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 57 185 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 185 257
  (Polychromatic418967fa.accept_15_11_5_2_1_520 56 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 185 257 (accept_3_2 55 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 185 257 (Polychromatic418967fa.accept_13_2_3_10_1_658 54 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 185 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 53 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 185 257 (accept_3_2 52 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 185 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 51 185 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 185 257
  (Polychromatic418967fa.accept_7_1_3_5_1_33 50 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 185 257 (accept_3_2 49 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 185 257 (Polychromatic418967fa.accept_10_8_5_7_1_358 48 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 185 257 (Polychromatic418967fa.accept_17_13_15_2_1_654 47 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 185 257 (accept_3_2 46 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 185 257 (Polychromatic418967fa.accept_13_6_3_10_1_698 45 185
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 185 257
  (Polychromatic418967fa.accept_7_2_3_5_1_34 44 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 185 257 (accept_3_2 43 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 185 257 (Polychromatic418967fa.accept_10_2_5_7_1_1124 42 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 185 257 (Polychromatic418967fa.accept_13_2_3_10_1_658 41 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 185 257 (accept_3_2 40 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 185 257 (Polychromatic418967fa.accept_19_1_14_10_1_4619 39 185
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 185 257
  (Polychromatic418967fa.accept_10_8_5_7_1_358 38 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 185 257 (accept_3_2 37 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 185 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 36 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 185 257 (Polychromatic418967fa.accept_11_2_9_4_1_310 35 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 185 257 (accept_3_2 34 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 185 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 33 185
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 185 257
  (Polychromatic418967fa.accept_10_2_5_7_1_1124 32 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 185 257 (accept_3_2 31 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 185 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 30 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 185 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 29 185 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 185 257 (accept_3_2 28 185 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 185 257 (Polychromatic418967fa.accept_15_12_5_2_1_2786 27 185 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 185 257
  (Polychromatic418967fa.accept_14_12_3_5_1_1868 26 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 185 257 (accept_3_2 25 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 185 257 (Polychromatic418967fa.accept_11_2_9_4_1_310 24 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 185 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 23 185 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 185 257 (accept_3_2 22 185 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 185 257 (Polychromatic418967fa.accept_16_5_9_1_1_2070 21 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 185 257
  (Polychromatic418967fa.accept_13_7_3_10_1_656 20 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 185 257 (accept_3_2 19 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 185 257 (Polychromatic418967fa.accept_10_8_5_7_1_358 18 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 185 257 (Polychromatic418967fa.accept_25_17_10_7_1_15697 17 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 185 257 (accept_3_2 16 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 185 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 15 185 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 185 257
  (Polychromatic418967fa.accept_15_14_5_2_1_4761 14 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 185 257 (accept_3_2 13 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 185 257 (Polychromatic418967fa.accept_10_2_5_7_1_1124 12 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 185 257 (Polychromatic418967fa.accept_13_11_3_10_1_4374 11 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 185 257 (accept_3_2 10 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 185 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 9 185 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 185 257
  (Polychromatic418967fa.accept_7_1_3_5_1_33 8 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 185 257 (accept_3_2 7 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  185 257 (Polychromatic418967fa.accept_13_6_3_10_1_698 6 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 185 257 (Polychromatic418967fa.accept_16_5_9_1_1_2070 5 185 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 185 257 (accept_3_2 4 185 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 185 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 3 185 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 185 257
  (Polychromatic418967fa.accept_7_2_3_5_1_34 2 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 185 257 (accept_3_2 1 185 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 185
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 74 184 257 (Eq.refl
  Bool.true) (allA_of_3_0 74 184 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 75 183 257 (Eq.refl Bool.true)
  (allA_succ_of_accept 74 183 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 74 183 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 183 257 (accept_3_2 73 183 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 183 257 (Polychromatic418967fa.accept_15_12_3_2_1_2756 72 183 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 183 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 71 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 183 257 (accept_3_2 70 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 183 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 69 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 183 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 68 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 183 257 (accept_3_2 67 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 183 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 183 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 183 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 65 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 183 257 (accept_3_2 64 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 183 257 (Polychromatic418967fa.accept_11_8_7_4_1_3011 63 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 183 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 183 257 (accept_3_2 61 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 183 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 60 183 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 183 257
  (Polychromatic418967fa.accept_7_3_1_5_1_44 59 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 183 257 (accept_3_2 58 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 183 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 57 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 183 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 56 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 183 257 (accept_3_2 55 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 183 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 183 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 183 257
  (Polychromatic418967fa.accept_7_4_1_5_1_540 53 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 183 257 (accept_3_2 52 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 183 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 51 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 183 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 183 257 (accept_3_2 49 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 183 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 48 183 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 183 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 47 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 183 257 (accept_3_2 46 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 183 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 45 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 183 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 44 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 183 257 (accept_3_2 43 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 183 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 183 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 183 257
  (Polychromatic418967fa.accept_7_6_1_5_1_322 41 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 183 257 (accept_3_2 40 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 183 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 39 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 183 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 183 257 (accept_3_2 37 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 183 257 (Polychromatic418967fa.accept_10_6_3_7_1_2197 36 183 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 183 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 35 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 183 257 (accept_3_2 34 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 183 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 33 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 183 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 32 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 183 257 (accept_3_2 31 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 183 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 183 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 183 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 29 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 183 257 (accept_3_2 28 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 183 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 27 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 183 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 183 257 (accept_3_2 25 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 183 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 24 183 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 183 257
  (Polychromatic418967fa.accept_17_6_13_2_1_4549 23 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 183 257 (accept_3_2 22 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 183 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 21 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 183 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 20 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 183 257 (accept_3_2 19 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 183 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 183 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 183 257
  (Polychromatic418967fa.accept_7_3_1_5_1_44 17 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 183 257 (accept_3_2 16 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 183 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 15 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 183 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 14 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 183 257 (accept_3_2 13 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 183 257 (Polychromatic418967fa.accept_15_12_3_2_1_2756 12 183 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 183 257
  (Polychromatic418967fa.accept_7_4_1_5_1_540 11 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 183 257 (accept_3_2 10 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  183 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 9 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 183 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 8 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 183 257 (accept_3_2 7 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 183 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 183 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 183 257
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 5 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 183 257 (accept_3_2 4 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  183 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 3 183 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 183 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 183 257 (accept_3_2 1 183 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 183 257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 76 182 257 (Eq.refl Bool.true) (allA_succ_of_accept 75 182 257 (Polychromatic418967fa.accept_4_3_2_1_1_50
  75 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 182 257
  (Polychromatic418967fa.accept_10_4_2_7_1_373 74 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 182 257 (accept_3_2 73 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 182 257 (Polychromatic418967fa.accept_17_4_12_2_1_2349 72 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 182 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 182 257 (accept_3_2 70 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 182 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 182 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 182 257
  (Polychromatic418967fa.accept_11_2_6_4_1_3028 68 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 182 257 (accept_3_2 67 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 182 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 66 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 182 257 (Polychromatic418967fa.accept_10_5_2_7_1_345 65 182 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 182 257 (accept_3_2 64 182 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 182 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 182 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 182 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 62 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 182 257 (accept_3_2 61 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 182 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 60 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 182 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 182 257 (accept_3_2 58 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 182 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 182 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 182 257
  (Polychromatic418967fa.accept_12_8_2_5_1_844 56 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 182 257 (accept_3_2 55 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 182 257 (Polychromatic418967fa.accept_10_4_2_7_1_373 54 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 182 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 53 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 182 257 (accept_3_2 52 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 182 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 182 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 182 257
  (Polychromatic418967fa.accept_16_2_6_1_1_2069 50 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 182 257 (accept_3_2 49 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 182 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 48 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 182 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 182 257 (accept_3_2 46 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 182 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 182 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 182 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 44 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 182 257 (accept_3_2 43 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 182 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 42 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 182 257 (Polychromatic418967fa.accept_17_7_12_2_1_7105 41 182 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 182 257 (accept_3_2 40 182 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 182 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 182 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 182 257
  (Polychromatic418967fa.accept_17_4_12_2_1_2349 38 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 182 257 (accept_3_2 37 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 182 257 (Polychromatic418967fa.accept_21_15_14_5_1_9783 36 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 182 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 182 257 (accept_3_2 34 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 182 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 182 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 182 257
  (Polychromatic418967fa.accept_12_8_2_5_1_844 32 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 182 257 (accept_3_2 31 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 182 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 30 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 182 257 (Polychromatic418967fa.accept_10_9_2_7_1_1096 29 182 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 182 257 (accept_3_2 28 182 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 182 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 182 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 182 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 26 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 182 257 (accept_3_2 25 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 182 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 24 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 182 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 23 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 182 257 (accept_3_2 22 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 182 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 182 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 182 257
  (Polychromatic418967fa.accept_12_8_2_5_1_844 20 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 182 257 (accept_3_2 19 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 182 257 (Polychromatic418967fa.accept_16_2_6_1_1_2069 18 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 182 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 17 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 182 257 (accept_3_2 16 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 182 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 182 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 182 257
  (Polychromatic418967fa.accept_10_4_2_7_1_373 14 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 182 257 (accept_3_2 13 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 182 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 12 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 182 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 182 257 (accept_3_2 10 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 182 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 182 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 182 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 8 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 182 257 (accept_3_2 7 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  182 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 6 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 182 257 (Polychromatic418967fa.accept_10_5_2_7_1_345 5 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 182 257 (accept_3_2 4 182 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 182 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 182 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 182 257
  (Polychromatic418967fa.accept_11_2_6_4_1_3028 2 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 182 257 (accept_3_2 1 182 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 182
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 77 181 257 (Eq.refl
  Bool.true) (allA_of_3_0 77 181 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 78 180 257 (Eq.refl Bool.true)
  (allA_succ_of_accept 77 180 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 77 180 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 180 257 (accept_3_2 76 180 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 180 257 (Polychromatic418967fa.accept_19_18_9_10_1_4698 75 180 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 180 257
  (Polychromatic418967fa.accept_21_11_12_5_1_2224 74 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 180 257 (accept_3_2 73 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 180 257 (Polychromatic418967fa.accept_16_8_4_1_1_2102 72 180 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 180 257 (Polychromatic418967fa.accept_21_8_12_5_1_8209 71 180
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 180 257 (accept_3_2 70 180
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 180 257
  (Polychromatic418967fa.accept_8_5_4_1_1_111 69 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 180 257 (Polychromatic418967fa.accept_13_3_11_10_1_2647 68 180 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 180 257 (accept_3_2 67 180 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 180 257 (Polychromatic418967fa.accept_13_1_11_10_1_1258 66 180 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 180 257
  (Polychromatic418967fa.accept_22_21_4_15_1_9443 65 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 180 257 (accept_3_2 64 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 180 257 (Polychromatic418967fa.accept_14_7_12_5_1_1861 63 180 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 180 257 (Polychromatic418967fa.accept_16_14_4_1_1_3049 62 180
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 180 257 (accept_3_2 61 180
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 180 257
  (Polychromatic418967fa.accept_13_8_11_10_1_636 60 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 180 257 (Polychromatic418967fa.accept_14_3_12_5_1_153 59 180 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 180 257 (accept_3_2 58 180 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 180 257 (Polychromatic418967fa.accept_21_15_12_5_1_9766 57 180 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 180 257
  (Polychromatic418967fa.accept_13_4_11_10_1_1226 56 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 180 257 (accept_3_2 55 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 180 257 (Polychromatic418967fa.accept_13_2_11_10_1_1881 54 180 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 180 257 (Polychromatic418967fa.accept_8_5_4_1_1_111
  53 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 180 257 (accept_3_2 52
  180 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 180 257
  (Polychromatic418967fa.accept_13_12_11_10_1_2711 51 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 180 257 (Polychromatic418967fa.accept_19_12_9_10_1_12974 50 180 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 180 257 (accept_3_2 49 180 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 180 257 (Polychromatic418967fa.accept_21_6_12_5_1_6593 48 180
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 180 257
  (Polychromatic418967fa.accept_13_8_11_10_1_636 47 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 180 257 (accept_3_2 46 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 180 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 45 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 180 257 (Polychromatic418967fa.accept_16_12_4_1_1_1257 44 180 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 180 257 (accept_3_2 43 180 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 180 257 (Polychromatic418967fa.accept_13_3_11_10_1_2647 42 180
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 180 257
  (Polychromatic418967fa.accept_13_2_11_10_1_1881 41 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 180 257 (accept_3_2 40 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 180 257 (Polychromatic418967fa.accept_19_1_9_10_1_10391 39 180 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 180 257
  (Polychromatic418967fa.accept_13_12_11_10_1_2711 38 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 180 257 (accept_3_2 37 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 180 257 (Polychromatic418967fa.accept_21_15_12_5_1_9766 36 180 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 180 257
  (Polychromatic418967fa.accept_14_7_12_5_1_1861 35 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 180 257 (accept_3_2 34 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 180 257 (Polychromatic418967fa.accept_22_11_4_15_1_7835 33 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 180 257 (Polychromatic418967fa.accept_17_15_10_2_1_2309 32 180 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 180 257 (accept_3_2 31 180 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 180 257 (Polychromatic418967fa.accept_13_4_11_10_1_1226 30 180
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 180 257
  (Polychromatic418967fa.accept_8_5_4_1_1_111 29 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 180 257 (accept_3_2 28 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 180 257 (Polychromatic418967fa.accept_13_1_11_10_1_1258 27 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 180 257 (Polychromatic418967fa.accept_19_7_9_10_1_4600 26 180 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 180 257 (accept_3_2 25 180 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 180 257 (Polychromatic418967fa.accept_14_10_12_5_1_3466 24 180
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 180 257
  (Polychromatic418967fa.accept_19_4_9_10_1_8928 23 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 180 257 (accept_3_2 22 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 180 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 21 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 180 257 (Polychromatic418967fa.accept_19_1_9_10_1_10391 20 180 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 180 257 (accept_3_2 19 180 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 180 257 (Polychromatic418967fa.accept_19_18_9_10_1_4698 18 180
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 180 257
  (Polychromatic418967fa.accept_13_4_11_10_1_1226 17 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 180 257 (accept_3_2 16 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 180 257 (Polychromatic418967fa.accept_13_2_11_10_1_1881 15 180 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 180 257
  (Polychromatic418967fa.accept_13_1_11_10_1_1258 14 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 180 257 (accept_3_2 13 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 180 257 (Polychromatic418967fa.accept_13_12_11_10_1_2711 12 180 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 180 257
  (Polychromatic418967fa.accept_21_11_12_5_1_2224 11 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 180 257 (accept_3_2 10 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 180 257 (Polychromatic418967fa.accept_21_9_12_5_1_317 9 180 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 180 257 (Polychromatic418967fa.accept_13_8_11_10_1_636 8 180
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 180 257 (accept_3_2 7 180 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 180 257
  (Polychromatic418967fa.accept_19_6_9_10_1_15672 6 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 180 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 5 180 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 180 257 (accept_3_2 4 180 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 180 257 (Polychromatic418967fa.accept_13_3_11_10_1_2647 3 180 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 180 257
  (Polychromatic418967fa.accept_13_2_11_10_1_1881 2 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 180 257 (accept_3_2 1 180 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 180
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 79 179 257 (Eq.refl
  Bool.true) (allA_succ_of_accept 78 179 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 179 257
  (Polychromatic418967fa.accept_16_13_3_1_1_2100 77 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 179 257 (accept_3_2 76 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 179 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 75 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 179 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 74 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 179 257 (accept_3_2 73 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 179 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 72 179 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 179 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 71 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 179 257 (accept_3_2 70 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 179 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 69 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 179 257 (Polychromatic418967fa.accept_10_8_9_7_1_1118 68 179 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 179 257 (accept_3_2 67 179 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 179 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 179 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 179 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 65 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 179 257 (accept_3_2 64 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 179 257 (Polychromatic418967fa.accept_15_3_14_2_1_1888 63 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 179 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 179 257 (accept_3_2 61 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 179 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 60 179 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 179 257
  (Polychromatic418967fa.accept_19_2_8_10_1_11683 59 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 179 257 (accept_3_2 58 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 179 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 57 179 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 179 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 56 179 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 179 257 (accept_3_2 55 179 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 179 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 54
  179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 179 257
  (Polychromatic418967fa.accept_22_9_3_15_1_4527 53 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 179 257 (accept_3_2 52 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 179 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 51 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 179 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 179 257 (accept_3_2 49 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 179 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 48 179 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 179 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 47 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 179 257 (accept_3_2 46 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 179 257 (Polychromatic418967fa.accept_16_13_3_1_1_2100 45 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 179 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 44 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 179 257 (accept_3_2 43 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 179 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 179 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 179 257
  (Polychromatic418967fa.accept_7_6_4_5_1_314 41 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 179 257 (accept_3_2 40 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 179 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 39 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 179 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 179 257 (accept_3_2 37 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 179 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 36 179 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 179 257
  (Polychromatic418967fa.accept_15_5_14_2_1_1876 35 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 179 257 (accept_3_2 34 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 179 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 33 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 179 257 (Polychromatic418967fa.accept_10_2_9_7_1_720 32 179 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 179 257 (accept_3_2 31 179 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 179 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 179 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 179 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 29 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 179 257 (accept_3_2 28 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 179 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 27 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 179 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 179 257 (accept_3_2 25 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 179 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 24 179 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 179 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 23 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 179 257 (accept_3_2 22 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 179 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 21 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 179 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 20 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 179 257 (accept_3_2 19 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 179 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 179 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 179 257
  (Polychromatic418967fa.accept_19_17_8_10_1_7457 17 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 179 257 (accept_3_2 16 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 179 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 15 179 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 179 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 14 179 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 179 257 (accept_3_2 13 179 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 179 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 12
  179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 179 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 11 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 179 257 (accept_3_2 10 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  179 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 9 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 179 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 8 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 179 257 (accept_3_2 7 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 179 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 179 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 179 257
  (Polychromatic418967fa.accept_15_5_14_2_1_1876 5 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 179 257 (accept_3_2 4 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  179 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 3 179 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 179 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 179 257 (accept_3_2 1 179 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 179 257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 80 178 257 (Eq.refl Bool.true) (allA_of_3_0 80 178 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 81 177 257 (Eq.refl Bool.true) (allA_succ_of_accept 80 177 257 (Polychromatic418967fa.accept_6_2_3_5_1_26
  80 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 177 257 (accept_3_2 79
  177 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 177 257
  (Polychromatic418967fa.accept_15_3_12_2_1_507 78 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 177 257 (Polychromatic418967fa.accept_13_12_8_10_1_1879 77 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 177 257 (accept_3_2 76 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 177 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 75 177 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 177 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 74 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 177 257 (accept_3_2 73 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 177 257 (Polychromatic418967fa.accept_13_7_8_10_1_2663 72 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 177 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 71 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 177 257 (accept_3_2 70 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 177 257 (Polychromatic418967fa.accept_13_4_8_10_1_671 69 177 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 177 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 68 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 177 257 (accept_3_2 67 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 177 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 66 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 177 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 65 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 177 257 (accept_3_2 64 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 177 257 (Polychromatic418967fa.accept_11_8_1_4_1_2318 63 177 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 177 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 62 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 177 257 (accept_3_2 61 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 177 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 60 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 177 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 59 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 177 257 (accept_3_2 58 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 177 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 57 177 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 177 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 56 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 177 257 (accept_3_2 55 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 177 257 (Polychromatic418967fa.accept_13_2_8_10_1_1902 54 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 177 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 53 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 177 257 (accept_3_2 52 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 177 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 51 177 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 177 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 50 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 177 257 (accept_3_2 49 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 177 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 48 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 177 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 47 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 177 257 (accept_3_2 46 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 177 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 45 177 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 177 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 44 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 177 257 (accept_3_2 43 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 177 257 (Polychromatic418967fa.accept_18_6_15_5_1_6563 42 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 177 257 (Polychromatic418967fa.accept_11_8_1_4_1_2318 41 177 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 177 257 (accept_3_2 40 177 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 177 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 39 177 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 177 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 38 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 177 257 (accept_3_2 37 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 177 257 (Polychromatic418967fa.accept_15_6_12_2_1_2803 36 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 177 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 35 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 177 257 (accept_3_2 34 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 177 257 (Polychromatic418967fa.accept_13_7_8_10_1_2663 33 177 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 177 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 32 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 177 257 (accept_3_2 31 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 177 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 30 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 177 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 29 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 177 257 (accept_3_2 28 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 177 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 27 177 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 177 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 26 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 177 257 (accept_3_2 25 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 177 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 24 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 177 257 (Polychromatic418967fa.accept_19_4_6_10_1_7396 23 177 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 177 257 (accept_3_2 22 177 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 177 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 21 177 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 177 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 20 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 177 257 (accept_3_2 19 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 177 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 18 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 177 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 17 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 177 257 (accept_3_2 16 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 177 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 15 177 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 177 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 14 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 177 257 (accept_3_2 13 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 177 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 12 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 177 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 11 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 177 257 (accept_3_2 10 177 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 177 257 (Polychromatic418967fa.accept_17_9_7_2_1_2347 9 177 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 177 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 8 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 177 257 (accept_3_2 7 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  177 257 (Polychromatic418967fa.accept_15_6_12_2_1_2803 6 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 177 257 (Polychromatic418967fa.accept_13_5_8_10_1_4363 5 177 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 177 257 (accept_3_2 4 177 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 177 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 3 177 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 177 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 2 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 177 257 (accept_3_2 1 177 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 177
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 82 176 257 (Eq.refl
  Bool.true) (allA_succ_of_accept 81 176 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 176 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 176 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 80
  176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 176 257 (accept_3_2 79
  176 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 176 257
  (Polychromatic418967fa.accept_19_2_5_10_1_4608 78 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 176 257 (Polychromatic418967fa.accept_13_12_7_10_1_2662 77 176 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 176 257 (accept_3_2 76 176 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 176 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 75 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 176 257
  (Polychromatic418967fa.accept_7_4_1_5_1_540 74 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 176 257 (accept_3_2 73 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 176 257 (Polychromatic418967fa.accept_17_4_6_2_1_5871 72 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 176 257 (Polychromatic418967fa.accept_10_1_6_7_1_710 71 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 176 257 (accept_3_2 70 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 176 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 176 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 176 257
  (Polychromatic418967fa.accept_13_3_7_10_1_668 68 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 176 257 (accept_3_2 67 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 176 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 66 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 176 257 (Polychromatic418967fa.accept_15_5_11_2_1_1095 65 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 176 257 (accept_3_2 64 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 176 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 63 176 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 176 257
  (Polychromatic418967fa.accept_7_6_1_5_1_322 62 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 176 257 (accept_3_2 61 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 176 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 60 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 176 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 59 176 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 176 257 (accept_3_2 58 176 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 176 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 176 257
  (Polychromatic418967fa.accept_13_4_7_10_1_1200 56 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 176 257 (accept_3_2 55 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 176 257 (Polychromatic418967fa.accept_15_9_11_2_1_1882 54 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 176 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 53 176 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 176 257 (accept_3_2 52 176 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 176 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 51 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 176 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 50 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 176 257 (accept_3_2 49 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 176 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 48 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 176 257 (Polychromatic418967fa.accept_13_8_7_10_1_4362 47 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 176 257 (accept_3_2 46 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 176 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 176 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 176 257
  (Polychromatic418967fa.accept_18_8_14_5_1_2778 44 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 176 257 (accept_3_2 43 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 176 257 (Polychromatic418967fa.accept_13_3_7_10_1_668 42 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 176 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 41 176 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 176 257 (accept_3_2 40 176 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 176 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 39 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 176 257
  (Polychromatic418967fa.accept_7_3_1_5_1_44 38 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 176 257 (accept_3_2 37 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 176 257 (Polychromatic418967fa.accept_15_6_11_2_1_2801 36 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 176 257 (Polychromatic418967fa.accept_15_5_11_2_1_1095 35 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 176 257 (accept_3_2 34 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 176 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 176 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 176 257
  (Polychromatic418967fa.accept_7_4_1_5_1_540 32 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 176 257 (accept_3_2 31 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 176 257 (Polychromatic418967fa.accept_13_4_7_10_1_1200 30 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 176 257 (Polychromatic418967fa.accept_13_3_7_10_1_668 29 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 176 257 (accept_3_2 28 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 176 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 27 176 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 176 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 26 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 176 257 (accept_3_2 25 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 176 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 24 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 176 257 (Polychromatic418967fa.accept_10_3_6_7_1_2188 23 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 176 257 (accept_3_2 22 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 176 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 176 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 176 257
  (Polychromatic418967fa.accept_7_6_1_5_1_322 20 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 176 257 (accept_3_2 19 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 176 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 18 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 176 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 17 176 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 176 257 (accept_3_2 16 176 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 176 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 15 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 176 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 14 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 176 257 (accept_3_2 13 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 176 257 (Polychromatic418967fa.accept_13_12_7_10_1_2662 12 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 176 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 11 176 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 176 257 (accept_3_2 10 176 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 176 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 176 257
  (Polychromatic418967fa.accept_13_8_7_10_1_4362 8 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 176 257 (accept_3_2 7 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  176 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 6 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 176 257 (Polychromatic418967fa.accept_15_5_11_2_1_1095 5 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 176 257 (accept_3_2 4 176 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 176 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 3 176 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 176 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 2 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 176 257 (accept_3_2 1 176 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 176
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 83 175 257 (Eq.refl
  Bool.true) (allA_of_3_0 83 175 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 84 174 257 (Eq.refl Bool.true)
  (allA_succ_of_accept 83 174 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 83 174 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 174 257 (accept_3_2 82 174 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 174 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 81 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 174 257 (Polychromatic418967fa.accept_9_8_3_5_1_241
  80 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 174 257 (accept_3_2 79
  174 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 174 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 78 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 174 257 (Polychromatic418967fa.accept_16_13_14_1_1_2094 77 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 174 257 (accept_3_2 76 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 174 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 174 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 174 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 74 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 174 257 (accept_3_2 73 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 174 257 (Polychromatic418967fa.accept_10_2_4_7_1_352 72 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 174 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 174 257 (accept_3_2 70 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 174 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 69 174 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 174 257
  (Polychromatic418967fa.accept_11_2_9_4_1_310 68 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 174 257 (accept_3_2 67 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 174 257 (Polychromatic418967fa.accept_17_15_4_2_1_8419 66 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 174 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 65 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 174 257 (accept_3_2 64 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 174 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 174 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 174 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 62 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 174 257 (accept_3_2 61 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 174 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 60 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 174 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 174 257 (accept_3_2 58 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 174 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 57 174 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 174 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 56 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 174 257 (accept_3_2 55 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 174 257 (Polychromatic418967fa.accept_13_2_5_10_1_250 54 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 174 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 53 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 174 257 (accept_3_2 52 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 174 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 174 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 174 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 50 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 174 257 (accept_3_2 49 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 174 257 (Polychromatic418967fa.accept_22_4_20_15_1_7892 48 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 174 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 174 257 (accept_3_2 46 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 174 257 (Polychromatic418967fa.accept_13_6_5_10_1_1213 45 174 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 174 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 44 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 174 257 (accept_3_2 43 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 174 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 42 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 174 257 (Polychromatic418967fa.accept_10_1_4_7_1_374 41 174 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 174 257 (accept_3_2 40 174 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 174 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 174 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 174 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 38 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 174 257 (accept_3_2 37 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 174 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 36 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 174 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 174 257 (accept_3_2 34 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 174 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 33 174 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 174 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 32 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 174 257 (accept_3_2 31 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 174 257 (Polychromatic418967fa.accept_13_4_5_10_1_1247 30 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 174 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 29 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 174 257 (accept_3_2 28 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 174 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 174 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 174 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 26 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 174 257 (accept_3_2 25 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 174 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 24 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 174 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 23 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 174 257 (accept_3_2 22 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 174 257 (Polychromatic418967fa.accept_10_1_4_7_1_374 21 174 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 174 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 20 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 174 257 (accept_3_2 19 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 174 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 18 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 174 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 17 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 174 257 (accept_3_2 16 174 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 174 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 174 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 174 257
  (Polychromatic418967fa.accept_23_14_13_4_1_14014 14 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 174 257 (accept_3_2 13 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 174 257 (Polychromatic418967fa.accept_10_2_4_7_1_352 12 174 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 174 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 174 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 174 257 (accept_3_2 10 174 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 174 257 (Polychromatic418967fa.accept_17_9_4_2_1_2298
  9 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 174 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 8 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 174 257 (accept_3_2 7 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  174 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 6 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 174 257 (Polychromatic418967fa.accept_19_5_3_10_1_4641 5 174 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 174 257 (accept_3_2 4 174 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 174 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 174 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 174 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 2 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 174 257 (accept_3_2 1 174 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 174
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 85 173 257
  (Eq.refl Bool.true) (allA_succ_of_accept 84 173 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 84 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 173 257
  (Polychromatic418967fa.accept_13_5_4_10_1_1244 83 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 173 257 (accept_3_2 82 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 173 257 (Polychromatic418967fa.accept_15_6_8_2_1_104 81 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 173 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 80 173 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 173 257 (accept_3_2 79 173 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 173 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 78 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 173 257
  (Polychromatic418967fa.accept_23_8_12_4_1_12469 77 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 173 257 (accept_3_2 76 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 173 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 75 173 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 173 257 (Polychromatic418967fa.accept_10_4_3_7_1_1110 74 173
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 173 257 (accept_3_2 73 173
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 173 257
  (Polychromatic418967fa.accept_13_7_4_10_1_2675 72 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 173 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 71 173 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 173 257 (accept_3_2 70 173 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 173 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 69 173 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 173 257 (Polychromatic418967fa.accept_8_4_5_1_1_299
  68 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 173 257 (accept_3_2 67
  173 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 173 257
  (Polychromatic418967fa.accept_9_3_2_5_1_234 66 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 173 257 (Polychromatic418967fa.accept_10_5_3_7_1_1108 65 173 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 173 257 (accept_3_2 64 173 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 173 257 (Polychromatic418967fa.accept_13_11_4_10_1_3440 63 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 173 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 62 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 173 257 (accept_3_2 61 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 173 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 60 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 173 257 (Polychromatic418967fa.accept_13_7_4_10_1_2675 59 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 173 257 (accept_3_2 58 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 173 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 57 173 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 173 257
  (Polychromatic418967fa.accept_10_6_3_7_1_2197 56 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 173 257 (accept_3_2 55 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 173 257 (Polychromatic418967fa.accept_10_4_3_7_1_1110 54 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 173 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 53 173 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 173 257 (accept_3_2 52 173 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 173 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 51 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 173 257
  (Polychromatic418967fa.accept_13_11_4_10_1_3440 50 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 173 257 (accept_3_2 49 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 173 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 48 173 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 173 257 (Polychromatic418967fa.accept_13_8_4_10_1_4358 47 173
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 173 257 (accept_3_2 46 173
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 173 257
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 45 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 173 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 44 173 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 173 257 (accept_3_2 43 173 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 173 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 42 173 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 173 257
  (Polychromatic418967fa.accept_16_9_13_1_1_3069 41 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 173 257 (accept_3_2 40 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 173 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 39 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 173 257 (Polychromatic418967fa.accept_22_16_19_15_1_15696 38 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 173 257 (accept_3_2 37 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 173 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 36 173 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 173 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 35 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 173 257 (accept_3_2 34 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 173 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 33 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 173 257 (Polychromatic418967fa.accept_13_6_4_10_1_660 32 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 173 257 (accept_3_2 31 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 173 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 30 173 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 173 257
  (Polychromatic418967fa.accept_11_7_8_4_1_718 29 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 173 257 (accept_3_2 28 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 173 257 (Polychromatic418967fa.accept_13_1_4_10_1_622 27 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 173 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 26 173 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 173 257 (accept_3_2 25 173 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 173 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 24 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 173 257
  (Polychromatic418967fa.accept_11_1_8_4_1_717 23 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 173 257 (accept_3_2 22 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 173 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 21 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 173 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 20 173 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 173 257 (accept_3_2 19 173 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 173 257 (Polychromatic418967fa.accept_11_7_8_4_1_718 18 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 173 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 17 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 173 257 (accept_3_2 16 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 173 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 15 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 173 257 (Polychromatic418967fa.accept_10_4_3_7_1_1110 14 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 173 257 (accept_3_2 13 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 173 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 12 173 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 173 257
  (Polychromatic418967fa.accept_13_11_4_10_1_3440 11 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 173 257 (accept_3_2 10 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 173 257 (Polychromatic418967fa.accept_15_9_8_2_1_1109 9 173 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 173 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 8 173 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 173 257 (accept_3_2 7 173 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 173 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 6
  173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 173 257
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 5 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 173 257 (accept_3_2 4 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  173 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 3 173 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 173 257 (Polychromatic418967fa.accept_23_2_12_4_1_13971 2 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 173 257 (accept_3_2 1 173 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 173
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 86 172 257
  (Eq.refl Bool.true) (allA_of_3_0 86 172 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 87 171 257 (Eq.refl
  Bool.true) (allA_succ_of_accept 86 171 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 86 171 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 171 257 (accept_3_2 85 171 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 171 257 (Polychromatic418967fa.accept_10_4_1_7_1_371 84 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 171 257
  (Polychromatic418967fa.accept_13_5_2_10_1_248 83 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 171 257 (accept_3_2 82 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 171 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 81 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 171 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 80 171 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 171 257 (accept_3_2 79 171 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 171 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 171 257
  (Polychromatic418967fa.accept_13_12_2_10_1_2698 77 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 171 257 (accept_3_2 76 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 171 257 (Polychromatic418967fa.accept_23_6_10_4_1_15695 75 171 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 171 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 74
  171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 171 257 (accept_3_2 73
  171 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 171 257
  (Polychromatic418967fa.accept_7_2_3_5_1_34 72 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 171 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 71 171 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 171 257 (accept_3_2 70 171 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 171 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 69 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 171 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 68 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 171 257 (accept_3_2 67 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 171 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 171 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 65 171 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 171 257 (accept_3_2 64 171 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 171 257 (Polychromatic418967fa.accept_13_11_2_10_1_4399 63 171 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 171 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 171 257 (accept_3_2 61 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 171 257 (Polychromatic418967fa.accept_13_8_2_10_1_652 60 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 171 257 (Polychromatic418967fa.accept_23_13_10_4_1_12534 59 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 171 257 (accept_3_2 58 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 171 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 57 171 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 171 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 56 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 171 257 (accept_3_2 55 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 171 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 171 257 (Polychromatic418967fa.accept_15_8_6_2_1_1128 53 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 171 257 (accept_3_2 52 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 171 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 51 171 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 171 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 171 257 (accept_3_2 49 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 171 257 (Polychromatic418967fa.accept_18_12_9_5_1_2771 48 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 171 257 (Polychromatic418967fa.accept_13_8_2_10_1_652 47 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 171 257 (accept_3_2 46 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 171 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 45 171
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 171 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 44 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 171 257 (accept_3_2 43 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 171 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 171 257 (Polychromatic418967fa.accept_15_11_6_2_1_1106 41 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 171 257 (accept_3_2 40 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 171 257 (Polychromatic418967fa.accept_21_18_3_5_1_9796 39 171
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 171 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 171 257 (accept_3_2 37 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 171 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 36 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 171 257 (Polychromatic418967fa.accept_11_2_6_4_1_3028 35 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 171 257 (accept_3_2 34 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 171 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 33 171
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 171 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 32 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 171 257 (accept_3_2 31 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 171 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 171 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 29 171 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 171 257 (accept_3_2 28 171 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 171 257 (Polychromatic418967fa.accept_15_12_6_2_1_2760 27 171 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 171 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 171 257 (accept_3_2 25 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 171 257 (Polychromatic418967fa.accept_10_4_1_7_1_371 24 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 171 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 23 171 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 171 257 (accept_3_2 22 171 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 171 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 21 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 171 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 20 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 171 257 (accept_3_2 19 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 171 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 171 257 (Polychromatic418967fa.accept_23_17_10_4_1_15694 17 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 171 257 (accept_3_2 16 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 171 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 15 171 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 171 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 171 257 (accept_3_2 13 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 171 257 (Polychromatic418967fa.accept_13_12_2_10_1_2698 12 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 171 257 (Polychromatic418967fa.accept_13_11_2_10_1_4399 11 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 171 257 (accept_3_2 10 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 171 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 9 171 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 171 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 8 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 171 257 (accept_3_2 7 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  171 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 171 257 (Polychromatic418967fa.accept_13_5_2_10_1_248 5 171 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 171 257 (accept_3_2 4 171 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 171 257 (Polychromatic418967fa.accept_13_3_2_10_1_2697 3 171 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 171 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 171 257 (accept_3_2 1 171 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 171
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 88 170 257
  (Eq.refl Bool.true) (allA_succ_of_accept 87 170 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 170 257
  (Polychromatic418967fa.accept_15_11_5_2_1_520 86 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 170 257 (accept_3_2 85 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 170 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 84 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 170 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 83 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 170 257 (accept_3_2 82 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 170 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 170 257
  (Polychromatic418967fa.accept_7_3_2_5_1_147 80 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 170 257 (accept_3_2 79 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 170 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 78 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 170 257 (Polychromatic418967fa.accept_14_7_2_5_1_4528 77 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 170 257 (accept_3_2 76 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 170 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 170 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 170 257
  (Polychromatic418967fa.accept_7_4_2_5_1_527 74 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 170 257 (accept_3_2 73 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 170 257 (Polychromatic418967fa.accept_15_12_5_2_1_2786 72 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 170 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 170 257 (accept_3_2 70 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 170 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 170 257
  (Polychromatic418967fa.accept_12_8_2_5_1_844 68 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 170 257 (accept_3_2 67 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 170 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 66 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 170 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 65 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 170 257 (accept_3_2 64 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 170 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 170 257
  (Polychromatic418967fa.accept_19_5_18_10_1_4604 62 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 170 257 (accept_3_2 61 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 170 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 60 170 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 170 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 170 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 170 257 (accept_3_2 58 170 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 170 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 57
  170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 170 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 56 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 170 257 (accept_3_2 55 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 170 257 (Polychromatic418967fa.accept_11_10_5_4_1_711 54 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 170 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 53 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 170 257 (accept_3_2 52 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 170 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 170 257
  (Polychromatic418967fa.accept_13_11_1_10_1_648 50 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 170 257 (accept_3_2 49 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 170 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 48 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 170 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 170 257 (accept_3_2 46 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 170 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 170 257
  (Polychromatic418967fa.accept_12_8_2_5_1_844 44 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 170 257 (accept_3_2 43 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 170 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 42 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 170 257 (Polychromatic418967fa.accept_15_11_5_2_1_520 41 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 170 257 (accept_3_2 40 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 170 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 170 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 170 257
  (Polychromatic418967fa.accept_7_3_2_5_1_147 38 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 170 257 (accept_3_2 37 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 170 257 (Polychromatic418967fa.accept_19_17_18_10_1_7485 36 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 35 170 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 170 257 (accept_3_2 34 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 170 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 170 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 170 257
  (Polychromatic418967fa.accept_7_4_2_5_1_527 32 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 170 257 (accept_3_2 31 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 170 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 30 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 170 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 29 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 170 257 (accept_3_2 28 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 170 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 170 257
  (Polychromatic418967fa.accept_15_11_5_2_1_520 26 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 170 257 (accept_3_2 25 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 170 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 24 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 170 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 23 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 170 257 (accept_3_2 22 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 170 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 170 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 20 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 170 257 (accept_3_2 19 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 170 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 18 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 170 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 17 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 170 257 (accept_3_2 16 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 170 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 170 257
  (Polychromatic418967fa.accept_15_14_5_2_1_4761 14 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 170 257 (accept_3_2 13 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 170 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 12 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 170 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 170 257 (accept_3_2 10 170 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 170 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 170 257
  (Polychromatic418967fa.accept_12_8_2_5_1_844 8 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 170 257 (accept_3_2 7 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  170 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 6 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 170 257 (Polychromatic418967fa.accept_19_5_18_10_1_4604 5 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 170 257 (accept_3_2 4 170 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 170 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 170 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 170 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 2 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 170 257 (accept_3_2 1 170 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 170
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 89 169 257
  (Eq.refl Bool.true) (allA_of_3_0 89 169 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 90 168 257 (Eq.refl
  Bool.true) (allA_succ_of_accept 89 168 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 89 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 168 257 (accept_3_2 88 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 168 257 (Polychromatic418967fa.accept_13_9_12_10_1_242 87 168 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 168 257
  (Polychromatic418967fa.accept_13_8_12_10_1_4414 86 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 85 168 257 (accept_3_2 85 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 168 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 84 168 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 168 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 83 168 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 168 257 (accept_3_2 82 168 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 168 257
  (Polychromatic418967fa.accept_17_13_15_2_1_654 81 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 168 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 80 168 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 168 257 (accept_3_2 79 168 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 168 257 (Polychromatic418967fa.accept_17_10_15_2_1_653 78 168 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 168 257
  (Polychromatic418967fa.accept_19_1_16_10_1_6026 77 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 168 257 (accept_3_2 76 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 168 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 75 168 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 168 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 74 168 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 168 257 (accept_3_2 73 168 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 168 257
  (Polychromatic418967fa.accept_13_7_12_10_1_640 72 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 168 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 71 168 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 168 257 (accept_3_2 70 168 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 168 257 (Polychromatic418967fa.accept_10_9_8_7_1_714 69 168 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 168 257
  (Polychromatic418967fa.accept_16_4_8_1_1_5257 68 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 168 257 (accept_3_2 67 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 168 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 66 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 168 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 65 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 168 257 (accept_3_2 64 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 168 257 (Polychromatic418967fa.accept_13_11_12_10_1_2652 63 168 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 168 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 62 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 168 257 (accept_3_2 61 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 168 257 (Polychromatic418967fa.accept_13_8_12_10_1_4414 60 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 168 257 (Polychromatic418967fa.accept_10_9_8_7_1_714 59 168 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 168 257 (accept_3_2 58 168 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 168 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 57 168 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 168 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 56 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 168 257 (accept_3_2 55 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 168 257 (Polychromatic418967fa.accept_13_2_12_10_1_2649 54 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 168 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 53 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 168 257 (accept_3_2 52 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 168 257 (Polychromatic418967fa.accept_11_7_3_4_1_729 51 168 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 168 257
  (Polychromatic418967fa.accept_13_11_12_10_1_2652 50 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 168 257 (accept_3_2 49 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 168 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 48 168 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 168 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 47 168 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 168 257 (accept_3_2 46 168 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 168 257 (Polychromatic418967fa.accept_10_5_8_7_1_2174
  45 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 168 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 44 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 168 257 (accept_3_2 43 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 168 257 (Polychromatic418967fa.accept_15_12_3_2_1_2756 42 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 168 257 (Polychromatic418967fa.accept_13_2_12_10_1_2649 41 168 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 168 257 (accept_3_2 40 168 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 168 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 39 168 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 168 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 38 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 168 257 (accept_3_2 37 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 168 257 (Polychromatic418967fa.accept_16_4_8_1_1_5257 36 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 168 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 35 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 168 257 (accept_3_2 34 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 168 257 (Polychromatic418967fa.accept_13_7_12_10_1_640 33 168 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 168 257
  (Polychromatic418967fa.accept_13_6_12_10_1_690 32 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 168 257 (accept_3_2 31 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 168 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 30 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 168 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 29 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 168 257 (accept_3_2 28 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 168 257 (Polychromatic418967fa.accept_15_12_3_2_1_2756 27 168 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 168 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 26 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 168 257 (accept_3_2 25 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 168 257 (Polychromatic418967fa.accept_13_11_12_10_1_2652 24 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 23 168 257 (Polychromatic418967fa.accept_16_7_8_1_1_3061 23 168 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 168 257 (accept_3_2 22 168 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 168 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 21 168 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 168 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 20 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 168 257 (accept_3_2 19 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 168 257 (Polychromatic418967fa.accept_11_7_3_4_1_729 18 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 168 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 17 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 168 257 (accept_3_2 16 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 168 257 (Polychromatic418967fa.accept_10_5_8_7_1_2174 15 168 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 168 257
  (Polychromatic418967fa.accept_15_14_3_2_1_2811 14 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 168 257 (accept_3_2 13 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 168 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 12 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 168 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 11 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 168 257 (accept_3_2 10 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 168 257 (Polychromatic418967fa.accept_10_9_8_7_1_714 9 168 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 168 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 8 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 168 257 (accept_3_2 7 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  168 257 (Polychromatic418967fa.accept_13_6_12_10_1_690 6 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 168 257 (Polychromatic418967fa.accept_10_5_8_7_1_2174 5 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 168 257 (accept_3_2 4 168 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 168 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 3 168 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 168 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 2 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 168 257 (accept_3_2 1 168 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 168
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 91 167 257
  (Eq.refl Bool.true) (allA_succ_of_accept 90 167 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 167 257
  (Polychromatic418967fa.accept_20_9_7_17_1_1655 89 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 167 257 (accept_3_2 88 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 167 257 (Polychromatic418967fa.accept_19_11_15_10_1_7406 87 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 86 167 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 86 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 167 257 (accept_3_2 85 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 167 257 (Polychromatic418967fa.accept_17_16_14_2_1_5841 84 167
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 167 257
  (Polychromatic418967fa.accept_11_6_2_4_1_1703 83 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 167 257 (accept_3_2 82 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 167 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 81 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 167 257 (Polychromatic418967fa.accept_13_2_11_10_1_1881 80 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 167 257 (accept_3_2 79 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 167 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 167 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 167 257
  (Polychromatic418967fa.accept_13_12_11_10_1_2711 77 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 167 257 (accept_3_2 76 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 167 257 (Polychromatic418967fa.accept_11_9_2_4_1_707 75 167 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 167 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 74 167 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 167 257 (accept_3_2 73 167 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 167 257 (Polychromatic418967fa.accept_11_6_2_4_1_1703
  72 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 167 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 71 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 167 257 (accept_3_2 70 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 167 257 (Polychromatic418967fa.accept_13_4_11_10_1_1226 69 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 167 257 (Polychromatic418967fa.accept_13_3_11_10_1_2647 68 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 167 257 (accept_3_2 67 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 167 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 167 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 167 257
  (Polychromatic418967fa.accept_21_2_20_5_1_6599 65 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 167 257 (accept_3_2 64 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 167 257 (Polychromatic418967fa.accept_19_6_15_10_1_2170 63 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 167 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 167 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 167 257 (accept_3_2 61 167 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 167 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 60 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 167 257
  (Polychromatic418967fa.accept_20_19_7_17_1_7030 59 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 167 257 (accept_3_2 58 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 167 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 57 167 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 167 257 (Polychromatic418967fa.accept_13_4_11_10_1_1226 56 167
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 167 257 (accept_3_2 55 167
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 167 257 (Polychromatic418967fa.accept_4_2_3_1_1_2
  54 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 167 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 53 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 167 257 (accept_3_2 52 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 167 257 (Polychromatic418967fa.accept_13_12_11_10_1_2711 51 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 50 167 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 167 257 (accept_3_2 49 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 167 257 (Polychromatic418967fa.accept_14_6_13_5_1_534 48 167
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 167 257
  (Polychromatic418967fa.accept_13_8_11_10_1_636 47 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 167 257 (accept_3_2 46 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 167 257 (Polychromatic418967fa.accept_27_18_5_14_1_3959 45 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 167 257 (Polychromatic418967fa.accept_19_6_15_10_1_2170 44 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 167 257 (accept_3_2 43 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 167 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 167 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 167 257
  (Polychromatic418967fa.accept_13_2_11_10_1_1881 41 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 167 257 (accept_3_2 40 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 167 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 39 167 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 167 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 167 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 167 257 (accept_3_2 37 167 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 167 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 36
  167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 167 257
  (Polychromatic418967fa.accept_21_14_20_5_1_12664 35 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 167 257 (accept_3_2 34 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 167 257 (Polychromatic418967fa.accept_17_16_14_2_1_5841 33 167 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 167 257 (Polychromatic418967fa.accept_7_4_6_5_1_141
  32 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 167 257 (accept_3_2 31
  167 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 167 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 30 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 167 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 29 167 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 167 257 (accept_3_2 28 167 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 167 257 (Polychromatic418967fa.accept_13_1_11_10_1_1258 27 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 167 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 167 257 (accept_3_2 25 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 167 257 (Polychromatic418967fa.accept_16_8_7_1_1_8875 24 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 167 257 (Polychromatic418967fa.accept_19_4_15_10_1_4602 23 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 167 257 (accept_3_2 22 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 167 257 (Polychromatic418967fa.accept_13_8_11_10_1_636 21 167
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 167 257
  (Polychromatic418967fa.accept_11_9_2_4_1_707 20 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 167 257 (accept_3_2 19 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 167 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 167 257 (Polychromatic418967fa.accept_11_6_2_4_1_1703 17 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 167 257 (accept_3_2 16 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 167 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 15 167 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 167 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 167 257 (accept_3_2 13 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 167 257 (Polychromatic418967fa.accept_13_12_11_10_1_2711 12 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 11 167 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 11 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 167 257 (accept_3_2 10 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 167 257 (Polychromatic418967fa.accept_11_9_2_4_1_707 9 167 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 167 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 8 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 167 257 (accept_3_2 7 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  167 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 167 257 (Polychromatic418967fa.accept_17_5_14_2_1_4568 5 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 167 257 (accept_3_2 4 167 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 167 257 (Polychromatic418967fa.accept_13_3_11_10_1_2647 3 167
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 167 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 167 257 (accept_3_2 1 167 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 167
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 92 166 257
  (Eq.refl Bool.true) (allA_of_3_0 92 166 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 93 165 257 (Eq.refl
  Bool.true) (allA_succ_of_accept 92 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 92 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 165 257 (accept_3_2 91 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 165 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 90 165 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 165 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 89 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 165 257 (accept_3_2 88 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 165 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 87 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 86 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 165 257 (accept_3_2 85 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 165 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 84 165 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 165 257
  (Polychromatic418967fa.accept_7_6_4_5_1_314 83 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 165 257 (accept_3_2 82 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 165 257 (Polychromatic418967fa.accept_19_5_13_10_1_11674 81 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 80 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 80 165 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 165 257 (accept_3_2 79 165 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 165 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 78 165 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 165 257
  (Polychromatic418967fa.accept_13_12_9_10_1_1223 77 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 165 257 (accept_3_2 76 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 165 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 75 165 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 74 165 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 165 257 (accept_3_2 73 165 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 165 257 (Polychromatic418967fa.accept_7_2_4_5_1_313
  72 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 165 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 71 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 165 257 (accept_3_2 70 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 165 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 69 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 68 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 165 257 (accept_3_2 67 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 165 257 (Polychromatic418967fa.accept_13_1_9_10_1_625 66 165 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 165 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 65 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 165 257 (accept_3_2 64 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 165 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 63 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 62 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 165 257 (accept_3_2 61 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 165 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 60 165 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 165 257
  (Polychromatic418967fa.accept_19_2_13_10_1_14204 59 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 165 257 (accept_3_2 58 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 165 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 57 165 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 56 165 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 165 257 (accept_3_2 55 165 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 165 257 (Polychromatic418967fa.accept_16_6_5_1_1_7761
  54 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 165 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 53 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 165 257 (accept_3_2 52 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 165 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 51 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 50 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 165 257 (accept_3_2 49 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 165 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 48 165 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 165 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 47 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 165 257 (accept_3_2 46 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 165 257 (Polychromatic418967fa.accept_13_6_9_10_1_1201 45 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 44 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 165 257 (accept_3_2 43 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 165 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 42 165 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 165 257
  (Polychromatic418967fa.accept_7_6_4_5_1_314 41 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 165 257 (accept_3_2 40 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 165 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 39 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 38 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 165 257 (accept_3_2 37 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 165 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 36 165 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 165 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 35 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 165 257 (accept_3_2 34 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 165 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 33 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 32 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 165 257 (accept_3_2 31 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 165 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 30 165 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 165 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 29 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 165 257 (accept_3_2 28 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 165 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 27 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 26 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 165 257 (accept_3_2 25 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 165 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 24 165 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 165 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 23 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 165 257 (accept_3_2 22 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 165 257 (Polychromatic418967fa.accept_17_4_12_2_1_2349 21 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 20 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 165 257 (accept_3_2 19 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 165 257 (Polychromatic418967fa.accept_10_8_5_7_1_358 18 165 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 165 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 17 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 165 257 (accept_3_2 16 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 165 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 15 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 14 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 165 257 (accept_3_2 13 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 165 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 12 165 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 165 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 11 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 165 257 (accept_3_2 10 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  165 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 9 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 8 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 165 257 (accept_3_2 7 165 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 165 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 6 165 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 165 257
  (Polychromatic418967fa.accept_19_5_13_10_1_11674 5 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 165 257 (accept_3_2 4 165 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 165 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 3 165 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 165 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 2 165 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 165 257 (accept_3_2 1 165 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 165
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 94 164
  257 (Eq.refl Bool.true) (allA_succ_of_accept 93 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 164 257
  (Polychromatic418967fa.accept_7_1_3_5_1_33 92 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 164 257 (accept_3_2 91 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 164 257 (Polychromatic418967fa.accept_13_12_8_10_1_1879 90 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 164 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 89 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 164 257 (accept_3_2 88 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 87 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 164 257
  (Polychromatic418967fa.accept_7_2_3_5_1_34 86 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 164 257 (accept_3_2 85 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 164 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 84 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 164 257 (Polychromatic418967fa.accept_10_3_4_7_1_353 83 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 164 257 (accept_3_2 82 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 164 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 164 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 80 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 164 257 (accept_3_2 79 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 164 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 78 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 164 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 77 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 164 257 (accept_3_2 76 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 75 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 164 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 74 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 164 257 (accept_3_2 73 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 164 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 72 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 164 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 71 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 164 257 (accept_3_2 70 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 164 257
  (Polychromatic418967fa.accept_14_12_10_5_1_2712 68 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 164 257 (accept_3_2 67 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 164 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 66 164 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 164 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 65 164 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 164 257 (accept_3_2 64 164 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 63
  164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 164 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 62 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 164 257 (accept_3_2 61 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 164 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 60 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 164 257 (Polychromatic418967fa.accept_13_7_8_10_1_2663 59 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 164 257 (accept_3_2 58 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 164 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 164 257
  (Polychromatic418967fa.accept_13_4_8_10_1_671 56 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 164 257 (accept_3_2 55 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 164 257 (Polychromatic418967fa.accept_13_2_8_10_1_1902 54 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 164 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 53 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 164 257 (accept_3_2 52 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 51 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 164 257
  (Polychromatic418967fa.accept_7_1_3_5_1_33 50 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 164 257 (accept_3_2 49 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 164 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 48 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 164 257 (Polychromatic418967fa.accept_19_9_12_10_1_10393 47 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 164 257 (accept_3_2 46 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 164 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 164 257
  (Polychromatic418967fa.accept_7_2_3_5_1_34 44 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 164 257 (accept_3_2 43 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 164 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 42 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 164 257 (Polychromatic418967fa.accept_10_1_4_7_1_374 41 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 164 257 (accept_3_2 40 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 39 164 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 164 257
  (Polychromatic418967fa.accept_11_5_10_4_1_1157 38 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 164 257 (accept_3_2 37 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 164 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 36 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 164 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 35 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 164 257 (accept_3_2 34 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 164 257
  (Polychromatic418967fa.accept_10_2_4_7_1_352 32 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 164 257 (accept_3_2 31 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 164 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 30 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 164 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 29 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 164 257 (accept_3_2 28 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 27 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 164 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 26 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 164 257 (accept_3_2 25 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 164 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 24 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 164 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 23 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 164 257 (accept_3_2 22 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 164 257
  (Polychromatic418967fa.accept_13_7_8_10_1_2663 20 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 164 257 (accept_3_2 19 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 164 257 (Polychromatic418967fa.accept_13_5_8_10_1_4363 18 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 164 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 17 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 164 257 (accept_3_2 16 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 15 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 164 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 14 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 164 257 (accept_3_2 13 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 164 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 12 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 164 257 (Polychromatic418967fa.accept_10_1_4_7_1_374 11 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 164 257 (accept_3_2 10 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 164 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 164 257
  (Polychromatic418967fa.accept_7_1_3_5_1_33 8 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 164 257 (accept_3_2 7 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  164 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 6 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 164 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 5 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 164 257 (accept_3_2 4 164 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 164 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 3 164 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 164 257
  (Polychromatic418967fa.accept_7_2_3_5_1_34 2 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 164 257 (accept_3_2 1 164 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 164
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 95 163
  257 (Eq.refl Bool.true) (allA_of_3_0 95 163 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 96 162 257
  (Eq.refl Bool.true) (allA_succ_of_accept 95 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 95 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 162 257 (accept_3_2 94 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 162 257 (Polychromatic418967fa.accept_13_2_6_10_1_2703 93 162
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 162 257
  (Polychromatic418967fa.accept_16_12_2_1_1_1215 92 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 162 257 (accept_3_2 91 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 162 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 90 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 162 257 (Polychromatic418967fa.accept_10_9_2_7_1_1096 89 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 162 257 (accept_3_2 88 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 162 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 162 257
  (Polychromatic418967fa.accept_16_6_2_1_1_4081 86 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 162 257 (accept_3_2 85 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 162 257 (Polychromatic418967fa.accept_10_4_2_7_1_373 84 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 83 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 162 257 (accept_3_2 82 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 162 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 81 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 162 257
  (Polychromatic418967fa.accept_7_3_1_5_1_44 80 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 162 257 (accept_3_2 79 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 162 257 (Polychromatic418967fa.accept_11_1_8_4_1_717 78 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 162 257 (Polychromatic418967fa.accept_13_12_6_10_1_667 77 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 162 257 (accept_3_2 76 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 162 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 162 257
  (Polychromatic418967fa.accept_7_4_1_5_1_540 74 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 162 257 (accept_3_2 73 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 162 257 (Polychromatic418967fa.accept_17_4_9_2_1_9721 72 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 162 257 (accept_3_2 70 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 162 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 69 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 162 257
  (Polychromatic418967fa.accept_13_3_6_10_1_2658 68 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 162 257 (accept_3_2 67 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 162 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 66 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 162 257 (Polychromatic418967fa.accept_10_5_2_7_1_345 65 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 162 257 (accept_3_2 64 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 162 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 162 257
  (Polychromatic418967fa.accept_7_6_1_5_1_322 62 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 162 257 (accept_3_2 61 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 162 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 60 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 162 257 (accept_3_2 58 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 162 257 (Polychromatic418967fa.accept_13_5_6_10_1_2659 57 162 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 162 257
  (Polychromatic418967fa.accept_11_1_8_4_1_717 56 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 162 257 (accept_3_2 55 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 162 257 (Polychromatic418967fa.accept_10_4_2_7_1_373 54 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 162 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 53 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 162 257 (accept_3_2 52 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 162 257
  (Polychromatic418967fa.accept_15_5_12_2_1_2820 50 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 162 257 (accept_3_2 49 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 162 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 48 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 162 257 (accept_3_2 46 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 162 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 45 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 162 257
  (Polychromatic418967fa.accept_10_4_2_7_1_373 44 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 162 257 (accept_3_2 43 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 162 257 (Polychromatic418967fa.accept_13_3_6_10_1_2658 42 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 162 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 41 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 162 257 (accept_3_2 40 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 162 257
  (Polychromatic418967fa.accept_7_3_1_5_1_44 38 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 162 257 (accept_3_2 37 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 162 257 (Polychromatic418967fa.accept_15_6_12_2_1_2803 36 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 162 257 (accept_3_2 34 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 162 257 (Polychromatic418967fa.accept_15_3_12_2_1_507 33 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 162 257
  (Polychromatic418967fa.accept_7_4_1_5_1_540 32 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 162 257 (accept_3_2 31 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 162 257 (Polychromatic418967fa.accept_13_4_6_10_1_1199 30 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 162 257 (Polychromatic418967fa.accept_10_9_2_7_1_1096 29 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 162 257 (accept_3_2 28 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 162 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 162 257
  (Polychromatic418967fa.accept_22_4_8_15_1_3078 26 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 162 257 (accept_3_2 25 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 162 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 24 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 23 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 162 257 (accept_3_2 22 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 162 257 (Polychromatic418967fa.accept_15_6_12_2_1_2803 21 162 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 162 257
  (Polychromatic418967fa.accept_7_6_1_5_1_322 20 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 162 257 (accept_3_2 19 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 162 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 18 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 162 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 17 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 162 257 (accept_3_2 16 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 162 257
  (Polychromatic418967fa.accept_10_4_2_7_1_373 14 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 162 257 (accept_3_2 13 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 162 257 (Polychromatic418967fa.accept_11_1_8_4_1_717 12 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 162 257 (accept_3_2 10 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 162 257 (Polychromatic418967fa.accept_10_9_2_7_1_1096 9 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 162 257
  (Polychromatic418967fa.accept_21_8_15_5_1_8178 8 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 162 257 (accept_3_2 7 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  162 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 6 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 162 257 (Polychromatic418967fa.accept_10_5_2_7_1_345 5 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 162 257 (accept_3_2 4 162 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 162 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 162 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 162 257
  (Polychromatic418967fa.accept_13_2_6_10_1_2703 2 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 162 257 (accept_3_2 1 162 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 162
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 97 161
  257 (Eq.refl Bool.true) (allA_succ_of_accept 96 161 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 96 161 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 161 257
  (Polychromatic418967fa.accept_13_4_5_10_1_1247 95 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 161 257 (accept_3_2 94 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 161 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 93 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 161 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 92 161 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 161 257 (accept_3_2 91 161 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 161 257 (Polychromatic418967fa.accept_20_10_1_17_1_8614 90 161 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 161 257
  (Polychromatic418967fa.accept_19_13_9_10_1_2181 89 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 161 257 (accept_3_2 88 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 87 161 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 87 161 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 161 257 (Polychromatic418967fa.accept_10_6_1_7_1_342 86 161
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 161 257 (accept_3_2 85 161
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 161 257
  (Polychromatic418967fa.accept_9_3_8_5_1_65 84 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 161 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 83 161 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 161 257 (accept_3_2 82 161 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 161 257 (Polychromatic418967fa.accept_15_6_11_2_1_2801 81 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 161 257
  (Polychromatic418967fa.accept_11_3_7_4_1_1133 80 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 161 257 (accept_3_2 79 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 161 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 78 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 161 257 (Polychromatic418967fa.accept_19_1_9_10_1_10391 77 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 161 257 (accept_3_2 76 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 161 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 75 161 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 161 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 74 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 161 257 (accept_3_2 73 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 161 257 (Polychromatic418967fa.accept_14_2_7_5_1_5450 72 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 161 257 (Polychromatic418967fa.accept_13_6_5_10_1_1213 71 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 161 257 (accept_3_2 70 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 161 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 69 161 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 161 257
  (Polychromatic418967fa.accept_14_12_7_5_1_1107 68 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 161 257 (accept_3_2 67 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 161 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 66 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 161 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 65 161 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 161 257 (accept_3_2 64 161 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 161 257 (Polychromatic418967fa.accept_11_8_7_4_1_3011 63 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 161 257
  (Polychromatic418967fa.accept_17_11_8_2_1_3398 62 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 161 257 (accept_3_2 61 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 161 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 60 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 161 257 (Polychromatic418967fa.accept_21_17_14_5_1_9767 59 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 161 257 (accept_3_2 58 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 161 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 57 161 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 161 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 56 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 161 257 (accept_3_2 55 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 161 257 (Polychromatic418967fa.accept_10_4_1_7_1_371 54 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 161 257 (Polychromatic418967fa.accept_19_15_9_10_1_4615 53 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 161 257 (accept_3_2 52 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 161 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 51 161 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 161 257
  (Polychromatic418967fa.accept_15_5_11_2_1_1095 50 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 161 257 (accept_3_2 49 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 161 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 48 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 161 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 47 161 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 161 257 (accept_3_2 46 161 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 161 257 (Polychromatic418967fa.accept_13_6_5_10_1_1213 45 161 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 161 257
  (Polychromatic418967fa.accept_10_4_1_7_1_371 44 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 161 257 (accept_3_2 43 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 161 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 42 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 161 257 (Polychromatic418967fa.accept_11_8_7_4_1_3011 41 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 161 257 (accept_3_2 40 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 161 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 39 161 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 161 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 38 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 161 257 (accept_3_2 37 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 161 257 (Polychromatic418967fa.accept_10_6_1_7_1_342 36 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 161 257 (Polychromatic418967fa.accept_15_5_11_2_1_1095 35 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 161 257 (accept_3_2 34 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 161 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 33 161 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 161 257
  (Polychromatic418967fa.accept_13_6_5_10_1_1213 32 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 161 257 (accept_3_2 31 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 161 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 30 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 161 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 29 161 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 161 257 (accept_3_2 28 161 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 161 257 (Polychromatic418967fa.accept_17_10_8_2_1_8411 27 161 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 161 257
  (Polychromatic418967fa.accept_10_6_1_7_1_342 26 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 161 257 (accept_3_2 25 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 161 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 24 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 161 257 (Polychromatic418967fa.accept_14_9_7_5_1_1105 23 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 161 257 (accept_3_2 22 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 161 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 21 161 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 161 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 20 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 161 257 (accept_3_2 19 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 161 257 (Polychromatic418967fa.accept_19_18_9_10_1_4698 18 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 161 257 (Polychromatic418967fa.accept_13_4_5_10_1_1247 17 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 161 257 (accept_3_2 16 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 161 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 15 161 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 161 257
  (Polychromatic418967fa.accept_10_4_1_7_1_371 14 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 161 257 (accept_3_2 13 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 161 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 12 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 161 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 11 161 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 161 257 (accept_3_2 10 161 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 161 257 (Polychromatic418967fa.accept_14_9_7_5_1_1105 9 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 161 257
  (Polychromatic418967fa.accept_11_8_7_4_1_3011 8 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 161 257 (accept_3_2 7 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  161 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 6 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 161 257 (Polychromatic418967fa.accept_15_5_11_2_1_1095 5 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 161 257 (accept_3_2 4 161 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 161 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 3 161 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 161 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 2 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 161 257 (accept_3_2 1 161 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 161
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 98
  160 257 (Eq.refl Bool.true) (allA_of_3_0 98 160 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 99 159 257
  (Eq.refl Bool.true) (allA_succ_of_accept 98 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 98 159 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 159 257 (accept_3_2 97 159 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 159 257 (Polychromatic418967fa.accept_18_6_15_5_1_6563 96 159
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 159 257
  (Polychromatic418967fa.accept_20_15_19_17_1_722 95 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 94 159 257 (accept_3_2 94 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 93 159 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 93 159 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 159 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 92 159 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 159 257 (accept_3_2 91 159 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 90
  159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 159 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 89 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 159 257 (accept_3_2 88 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 159 257 (Polychromatic418967fa.accept_11_10_5_4_1_711 87 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 86 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 159 257 (accept_3_2 85 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 159 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 84 159 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 159 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 83 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 159 257 (accept_3_2 82 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 159 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 81 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 159 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 80 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 159 257 (accept_3_2 79 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 159 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 159 257
  (Polychromatic418967fa.accept_19_1_7_10_1_8926 77 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 159 257 (accept_3_2 76 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 159 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 75 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 74 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 159 257 (accept_3_2 73 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 159 257 (Polychromatic418967fa.accept_10_2_9_7_1_720 72 159 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 159 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 71 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 159 257 (accept_3_2 70 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 159 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 69 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 159 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 68 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 159 257 (accept_3_2 67 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 159 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 159 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 65 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 159 257 (accept_3_2 64 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 159 257 (Polychromatic418967fa.accept_13_11_3_10_1_4374 63 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 159 257 (accept_3_2 61 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 159 257 (Polychromatic418967fa.accept_18_6_15_5_1_6563 60 159 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 159 257
  (Polychromatic418967fa.accept_13_7_3_10_1_656 59 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 159 257 (accept_3_2 58 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 159 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 57 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 159 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 56 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 159 257 (accept_3_2 55 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 159 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 159 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 53 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 159 257 (accept_3_2 52 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 159 257 (Polychromatic418967fa.accept_21_9_12_5_1_317 51 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 159 257 (accept_3_2 49 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 159 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 48 159 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 159 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 47 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 159 257 (accept_3_2 46 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 159 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 45 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 159 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 44 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 159 257 (accept_3_2 43 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 159 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 159 257
  (Polychromatic418967fa.accept_13_2_3_10_1_658 41 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 159 257 (accept_3_2 40 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 159 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 39 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 159 257 (accept_3_2 37 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 159 257 (Polychromatic418967fa.accept_19_17_7_10_1_1171 36 159 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 159 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 35 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 159 257 (accept_3_2 34 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 159 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 33 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 159 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 32 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 159 257 (accept_3_2 31 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 159 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 159 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 29 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 159 257 (accept_3_2 28 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 159 257 (Polychromatic418967fa.accept_16_11_15_1_1_2074 27 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 159 257 (accept_3_2 25 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 159 257 (Polychromatic418967fa.accept_13_11_3_10_1_4374 24 159 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 159 257
  (Polychromatic418967fa.accept_15_8_9_2_1_1897 23 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 159 257 (accept_3_2 22 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 159 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 21 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 159 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 20 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 159 257 (accept_3_2 19 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 159 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 159 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 17 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 159 257 (accept_3_2 16 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 159 257 (Polychromatic418967fa.accept_13_2_3_10_1_658 15 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 14 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 159 257 (accept_3_2 13 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 159 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 12 159 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 159 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 11 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 159 257 (accept_3_2 10 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  159 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 9 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 159 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 8 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 159 257 (accept_3_2 7 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 159 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 159 257
  (Polychromatic418967fa.accept_16_5_15_1_1_2113 5 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 159 257 (accept_3_2 4 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  159 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 3 159 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 159 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 159 257 (accept_3_2 1 159 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 159
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 100
  158 257 (Eq.refl Bool.true) (allA_succ_of_accept 99 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 158 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 158 257
  (Polychromatic418967fa.accept_18_8_14_5_1_2778 98 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 158 257 (accept_3_2 97 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 158 257 (Polychromatic418967fa.accept_13_5_2_10_1_248 96 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 95 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 158 257 (accept_3_2 94 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 158 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 158 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 92 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 158 257 (accept_3_2 91 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 158 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 90 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 158 257 (Polychromatic418967fa.accept_10_9_8_7_1_714 89 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 158 257 (accept_3_2 88 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 158 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 158 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 86 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 158 257 (accept_3_2 85 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 158 257 (Polychromatic418967fa.accept_13_6_2_10_1_1240 84 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 83 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 158 257 (accept_3_2 82 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 158 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 158 257
  (Polychromatic418967fa.accept_12_8_2_5_1_844 80 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 158 257 (accept_3_2 79 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 158 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 78 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 158 257 (Polychromatic418967fa.accept_13_12_2_10_1_2698 77 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 158 257 (accept_3_2 76 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 158 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 158 257
  (Polychromatic418967fa.accept_22_8_4_15_1_11078 74 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 158 257 (accept_3_2 73 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 158 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 72 158 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 158 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 158 257 (accept_3_2 70 158 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 158 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 69
  158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 158 257
  (Polychromatic418967fa.accept_12_8_2_5_1_844 68 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 158 257 (accept_3_2 67 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 158 257 (Polychromatic418967fa.accept_15_6_8_2_1_104 66 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 158 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 65 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 158 257 (accept_3_2 64 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 158 257
  (Polychromatic418967fa.accept_7_6_4_5_1_314 62 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 158 257 (accept_3_2 61 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 158 257 (Polychromatic418967fa.accept_13_8_2_10_1_652 60 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 158 257 (accept_3_2 58 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 158 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 158 257
  (Polychromatic418967fa.accept_12_8_2_5_1_844 56 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 158 257 (accept_3_2 55 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 158 257 (Polychromatic418967fa.accept_15_9_8_2_1_1109 54 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 158 257 (Polychromatic418967fa.accept_19_15_6_10_1_4650 53 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 158 257 (accept_3_2 52 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 158 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 158 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 50 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 158 257 (accept_3_2 49 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 158 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 48 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 158 257 (accept_3_2 46 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 158 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 158 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 44 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 158 257 (accept_3_2 43 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 158 257 (Polychromatic418967fa.accept_13_3_2_10_1_2697 42 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 158 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 41 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 158 257 (accept_3_2 40 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 158 257
  (Polychromatic418967fa.accept_13_12_2_10_1_2698 38 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 158 257 (accept_3_2 37 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 158 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 36 158 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 158 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 158 257 (accept_3_2 34 158 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 158 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 33
  158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 158 257
  (Polychromatic418967fa.accept_12_8_2_5_1_844 32 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 158 257 (accept_3_2 31 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 158 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 30 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 158 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 29 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 158 257 (accept_3_2 28 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 158 257
  (Polychromatic418967fa.accept_18_8_14_5_1_2778 26 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 158 257 (accept_3_2 25 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 158 257 (Polychromatic418967fa.accept_13_11_2_10_1_4399 24 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 23 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 158 257 (accept_3_2 22 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 158 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 158 257
  (Polychromatic418967fa.accept_7_6_4_5_1_314 20 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 158 257 (accept_3_2 19 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 158 257 (Polychromatic418967fa.accept_13_5_2_10_1_248 18 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 158 257 (Polychromatic418967fa.accept_21_17_11_5_1_5060 17 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 158 257 (accept_3_2 16 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 158 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 158 257
  (Polychromatic418967fa.accept_17_14_5_2_1_4559 14 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 158 257 (accept_3_2 13 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 158 257 (Polychromatic418967fa.accept_13_12_2_10_1_2698 12 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 158 257 (accept_3_2 10 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 158 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 158 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 8 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 158 257 (accept_3_2 7 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  158 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 6 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 158 257 (Polychromatic418967fa.accept_10_5_8_7_1_2174 5 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 158 257 (accept_3_2 4 158 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 158 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 158 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 158 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 2 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 158 257 (accept_3_2 1 158 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 158
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  101 157 257 (Eq.refl Bool.true) (allA_of_3_0 101 157 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 102 156
  257 (Eq.refl Bool.true) (allA_succ_of_accept 101 156 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 101 156 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 156 257 (accept_3_2 100 156 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 156 257
  (Polychromatic418967fa.accept_17_14_3_2_1_5848 99 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 156 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 98 156 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 156 257 (accept_3_2 97 156 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 156 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 96 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 156 257 (Polychromatic418967fa.accept_7_4_2_5_1_527
  95 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 156 257 (accept_3_2 94
  156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 156 257
  (Polychromatic418967fa.accept_8_5_4_1_1_111 93 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 156 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 92 156 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 156 257 (accept_3_2 91 156 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 156 257 (Polychromatic418967fa.accept_17_5_3_2_1_5847 90 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 156 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 89 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 156 257 (accept_3_2 88 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 156 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 87 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 156 257 (Polychromatic418967fa.accept_11_9_2_4_1_707 86 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 156 257 (accept_3_2 85 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 156 257 (Polychromatic418967fa.accept_16_4_12_1_1_1204 84 156
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 156 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 83 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 156 257 (accept_3_2 82 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 156 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 81 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 156 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 80 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 156 257 (accept_3_2 79 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 156 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 78 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 156 257
  (Polychromatic418967fa.accept_8_5_4_1_1_111 77 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 156 257 (accept_3_2 76 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 156 257 (Polychromatic418967fa.accept_11_9_2_4_1_707 75 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 156 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 74 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 156 257 (accept_3_2 73 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 156 257 (Polychromatic418967fa.accept_11_6_2_4_1_1703 72 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 156 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 71 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 156 257 (accept_3_2 70 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 156 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 69 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 156 257 (Polychromatic418967fa.accept_15_8_6_2_1_1128 68 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 156 257 (accept_3_2 67 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 156 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 66 156 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 156 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 65 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 156 257 (accept_3_2 64 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 156 257 (Polychromatic418967fa.accept_10_3_6_7_1_2188 63 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 156 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 62 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 156 257 (accept_3_2 61 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 156 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 60 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 156 257
  (Polychromatic418967fa.accept_7_3_2_5_1_147 59 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 156 257 (accept_3_2 58 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 156 257 (Polychromatic418967fa.accept_15_12_6_2_1_2760 57 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 156 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 56 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 156 257 (accept_3_2 55 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 156 257 (Polychromatic418967fa.accept_19_16_4_10_1_7474 54 156 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 156 257
  (Polychromatic418967fa.accept_7_4_2_5_1_527 53 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 156 257 (accept_3_2 52 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 156 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 51 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 156 257 (Polychromatic418967fa.accept_11_6_2_4_1_1703 50 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 156 257 (accept_3_2 49 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 156 257 (Polychromatic418967fa.accept_17_14_3_2_1_5848 48 156
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 156 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 47 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 156 257 (accept_3_2 46 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 156 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 45 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 156 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 44 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 156 257 (accept_3_2 43 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 156 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 42 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 156 257
  (Polychromatic418967fa.accept_10_1_6_7_1_710 41 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 156 257 (accept_3_2 40 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 156 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 39 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 156 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 38 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 156 257 (accept_3_2 37 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 156 257 (Polychromatic418967fa.accept_16_4_12_1_1_1204 36 156 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 156 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 35 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 156 257 (accept_3_2 34 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 156 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 33 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 156 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 32 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 156 257 (accept_3_2 31 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 156 257 (Polychromatic418967fa.accept_22_8_2_15_1_6041 30 156 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 156 257
  (Polychromatic418967fa.accept_8_5_4_1_1_111 29 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 156 257 (accept_3_2 28 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 156 257 (Polychromatic418967fa.accept_15_12_6_2_1_2760 27 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 156 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 26 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 156 257 (accept_3_2 25 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 156 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 24 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 156 257
  (Polychromatic418967fa.accept_10_3_6_7_1_2188 23 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 156 257 (accept_3_2 22 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 156 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 21 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 156 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 20 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 156 257 (accept_3_2 19 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 156 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 18 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 156 257
  (Polychromatic418967fa.accept_7_3_2_5_1_147 17 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 156 257 (accept_3_2 16 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 156 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 15 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 156 257 (Polychromatic418967fa.accept_17_14_3_2_1_5848 14 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 156 257 (accept_3_2 13 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 156 257 (Polychromatic418967fa.accept_15_12_6_2_1_2760 12 156
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 156 257
  (Polychromatic418967fa.accept_7_4_2_5_1_527 11 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 156 257 (accept_3_2 10 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  156 257 (Polychromatic418967fa.accept_11_9_2_4_1_707 9 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 156 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 8 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 156 257 (accept_3_2 7 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 156 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 6 156 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 156 257
  (Polychromatic418967fa.accept_8_5_4_1_1_111 5 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 156 257 (accept_3_2 4 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  156 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 3 156 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 156 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 2 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 156 257 (accept_3_2 1 156 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 156
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  103 155 257 (Eq.refl Bool.true) (allA_succ_of_accept 102 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 155 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 155 257
  (Polychromatic418967fa.accept_7_3_1_5_1_44 101 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 155 257 (accept_3_2 100 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 155 257 (Polychromatic418967fa.accept_13_8_12_10_1_4414 99 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 98 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 155 257 (accept_3_2 97 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 155 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 96 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 155 257
  (Polychromatic418967fa.accept_7_4_1_5_1_540 95 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 155 257 (accept_3_2 94 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 155 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 93 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 155 257 (Polychromatic418967fa.accept_10_2_5_7_1_1124 92 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 155 257 (accept_3_2 91 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 155 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 155 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 89 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 155 257 (accept_3_2 88 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 155 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 87 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 86 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 155 257 (accept_3_2 85 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 155 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 84 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 155 257
  (Polychromatic418967fa.accept_7_6_1_5_1_322 83 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 155 257 (accept_3_2 82 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 155 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 81 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 155 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 80 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 155 257 (accept_3_2 79 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 155 257
  (Polychromatic418967fa.accept_19_1_3_10_1_8917 77 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 155 257 (accept_3_2 76 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 155 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 75 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 74 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 155 257 (accept_3_2 73 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 155 257 (Polychromatic418967fa.accept_10_2_5_7_1_1124 72 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 155 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 71 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 155 257 (accept_3_2 70 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 155 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 69 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 155 257 (Polychromatic418967fa.accept_10_8_5_7_1_358 68 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 155 257 (accept_3_2 67 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 155 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 155 257
  (Polychromatic418967fa.accept_20_5_15_17_1_7077 65 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 155 257 (accept_3_2 64 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 155 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 63 155 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 155 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 155 257 (accept_3_2 61 155 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 155 257 (Polychromatic418967fa.accept_7_4_1_5_1_540
  60 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 155 257
  (Polychromatic418967fa.accept_7_3_1_5_1_44 59 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 155 257 (accept_3_2 58 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 155 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 57 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 155 257 (Polychromatic418967fa.accept_15_11_5_2_1_520 56 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 155 257 (accept_3_2 55 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 155 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 155 257
  (Polychromatic418967fa.accept_7_4_1_5_1_540 53 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 155 257 (accept_3_2 52 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 155 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 51 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 155 257 (accept_3_2 49 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 155 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 48 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 155 257
  (Polychromatic418967fa.accept_13_8_12_10_1_4414 47 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 155 257 (accept_3_2 46 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 155 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 45 155 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 155 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 44 155 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 155 257 (accept_3_2 43 155 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 42
  155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 155 257
  (Polychromatic418967fa.accept_7_6_1_5_1_322 41 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 155 257 (accept_3_2 40 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 155 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 39 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 155 257 (accept_3_2 37 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 155 257 (Polychromatic418967fa.accept_21_15_8_5_1_12668 36 155 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 155 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 35 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 155 257 (accept_3_2 34 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 155 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 33 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 155 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 32 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 155 257 (accept_3_2 31 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 155 257
  (Polychromatic418967fa.accept_15_14_5_2_1_4761 29 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 155 257 (accept_3_2 28 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 155 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 27 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 155 257 (accept_3_2 25 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 155 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 24 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 155 257
  (Polychromatic418967fa.accept_10_3_5_7_1_330 23 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 155 257 (accept_3_2 22 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 155 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 21 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 155 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 20 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 155 257 (accept_3_2 19 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 155 257
  (Polychromatic418967fa.accept_7_3_1_5_1_44 17 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 155 257 (accept_3_2 16 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 155 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 15 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 14 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 155 257 (accept_3_2 13 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 155 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 12 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 155 257
  (Polychromatic418967fa.accept_7_4_1_5_1_540 11 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 155 257 (accept_3_2 10 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  155 257 (Polychromatic418967fa.accept_13_9_12_10_1_242 9 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 155 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 8 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 155 257 (accept_3_2 7 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 155 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 155 257
  (Polychromatic418967fa.accept_19_5_3_10_1_4641 5 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 155 257 (accept_3_2 4 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  155 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 3 155 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 155 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 155 257 (accept_3_2 1 155 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 155
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  104 154 257 (Eq.refl Bool.true) (allA_of_3_0 104 154 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 105 153
  257 (Eq.refl Bool.true) (allA_succ_of_accept 104 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 104 153 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 153 257 (accept_3_2 103 153 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 153 257 (Polychromatic418967fa.accept_7_4_6_5_1_141
  102 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 153 257
  (Polychromatic418967fa.accept_16_5_9_1_1_2070 101 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 153 257 (accept_3_2 100 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 153 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 99 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 98 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 153 257 (accept_3_2 97 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 153 257 (Polychromatic418967fa.accept_10_6_3_7_1_2197 96 153 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 153 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 95 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 153 257 (accept_3_2 94 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 153 257 (Polychromatic418967fa.accept_11_5_10_4_1_1157 93 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 92 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 153 257 (accept_3_2 91 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 153 257 (Polychromatic418967fa.accept_14_6_13_5_1_534 90 153 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 153 257
  (Polychromatic418967fa.accept_15_14_3_2_1_2811 89 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 153 257 (accept_3_2 88 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 153 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 87 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 86 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 153 257 (accept_3_2 85 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 153 257 (Polychromatic418967fa.accept_10_4_3_7_1_1110 84 153 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 153 257
  (Polychromatic418967fa.accept_19_7_1_10_1_4702 83 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 153 257 (accept_3_2 82 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 153 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 81 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 80 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 153 257 (accept_3_2 79 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 153 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 78 153 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 153 257
  (Polychromatic418967fa.accept_16_13_9_1_1_3022 77 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 153 257 (accept_3_2 76 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 153 257 (Polychromatic418967fa.accept_10_5_3_7_1_1108 75 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 74 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 153 257 (accept_3_2 73 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 153 257 (Polychromatic418967fa.accept_15_12_3_2_1_2756 72 153 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 153 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 71 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 153 257 (accept_3_2 70 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 153 257 (Polychromatic418967fa.accept_16_5_9_1_1_2070 69 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 68 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 153 257 (accept_3_2 67 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 153 257 (Polychromatic418967fa.accept_10_6_3_7_1_2197 66 153 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 153 257
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 65 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 153 257 (accept_3_2 64 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 153 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 63 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 62 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 153 257 (accept_3_2 61 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 153 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 60 153 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 153 257
  (Polychromatic418967fa.accept_15_14_3_2_1_2811 59 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 153 257 (accept_3_2 58 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 153 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 57 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 56 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 153 257 (accept_3_2 55 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 153 257 (Polychromatic418967fa.accept_10_4_3_7_1_1110 54 153 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 153 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 53 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 153 257 (accept_3_2 52 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 153 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 51 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 50 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 153 257 (accept_3_2 49 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 153 257 (Polychromatic418967fa.accept_14_6_13_5_1_534 48 153 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 153 257
  (Polychromatic418967fa.accept_19_9_1_10_1_4606 47 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 153 257 (accept_3_2 46 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 153 257 (Polychromatic418967fa.accept_10_5_3_7_1_1108 45 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 44 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 153 257 (accept_3_2 43 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 153 257 (Polychromatic418967fa.accept_15_12_3_2_1_2756 42 153 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 153 257
  (Polychromatic418967fa.accept_19_3_1_10_1_2193 41 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 153 257 (accept_3_2 40 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 153 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 39 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 38 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 153 257 (accept_3_2 37 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 153 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 36 153 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 153 257
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 35 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 153 257 (accept_3_2 34 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 153 257 (Polychromatic418967fa.accept_18_15_9_5_1_3934 33 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 32 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 153 257 (accept_3_2 31 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 153 257 (Polychromatic418967fa.accept_18_12_9_5_1_2771 30 153 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 153 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 29 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 153 257 (accept_3_2 28 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 153 257 (Polychromatic418967fa.accept_11_5_10_4_1_1157 27 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 26 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 153 257 (accept_3_2 25 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 153 257 (Polychromatic418967fa.accept_10_4_3_7_1_1110 24 153 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 153 257
  (Polychromatic418967fa.accept_19_4_1_10_1_7447 23 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 153 257 (accept_3_2 22 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 153 257 (Polychromatic418967fa.accept_16_5_9_1_1_2070 21 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 20 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 153 257 (accept_3_2 19 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 153 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 18 153 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 153 257
  (Polychromatic418967fa.accept_19_17_1_10_1_4671 17 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 153 257 (accept_3_2 16 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 153 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 15 153 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 153 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 14 153 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 153 257 (accept_3_2 13 153 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 153 257
  (Polychromatic418967fa.accept_15_12_3_2_1_2756 12 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 153 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 11 153 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 153 257 (accept_3_2 10 153 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 153 257 (Polychromatic418967fa.accept_19_9_1_10_1_4606 9 153 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 153 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 8 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 153 257 (accept_3_2 7 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  153 257 (Polychromatic418967fa.accept_10_6_3_7_1_2197 6 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 153 257 (Polychromatic418967fa.accept_10_5_3_7_1_1108 5 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 153 257 (accept_3_2 4 153 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 153 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 3 153 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 153 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 2 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 153 257 (accept_3_2 1 153 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 153
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 106 152 257 (Eq.refl Bool.true) (allA_succ_of_accept 105 152 257
  (Polychromatic418967fa.accept_6_3_2_5_1_32 105 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 152 257 (Polychromatic418967fa.accept_10_4_2_7_1_373 104 152 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 152 257 (accept_3_2 103 152 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 152 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 102 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 152 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 101 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 152 257 (accept_3_2 100 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 99 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 152 257 (Polychromatic418967fa.accept_12_2_8_5_1_408 98 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 152 257 (accept_3_2 97 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 152 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 96 152 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 152 257
  (Polychromatic418967fa.accept_10_5_2_7_1_345 95 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 152 257 (accept_3_2 94 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 152 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 92 152 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 152 257 (accept_3_2 91 152 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 152 257 (Polychromatic418967fa.accept_11_2_9_4_1_310 90 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 152 257
  (Polychromatic418967fa.accept_10_9_2_7_1_1096 89 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 152 257 (accept_3_2 88 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 87 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 152 257 (Polychromatic418967fa.accept_12_2_8_5_1_408 86 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 152 257 (accept_3_2 85 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 152 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 84 152 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 152 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 83 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 152 257 (accept_3_2 82 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 152 257 (Polychromatic418967fa.accept_14_10_12_5_1_3466 80 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 152 257 (accept_3_2 79 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 152 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 78 152 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 152 257
  (Polychromatic418967fa.accept_13_12_9_10_1_1223 77 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 152 257 (accept_3_2 76 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 75 152 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 152 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 74 152 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 152 257 (accept_3_2 73 152 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 152 257
  (Polychromatic418967fa.accept_25_22_2_7_1_15693 72 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 152 257 (Polychromatic418967fa.accept_13_6_9_10_1_1201 71 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 152 257 (accept_3_2 70 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 152 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 152 257
  (Polychromatic418967fa.accept_11_2_9_4_1_310 68 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 152 257 (accept_3_2 67 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 152 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 66 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 152 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 65 152 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 152 257 (accept_3_2 64 152 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 63 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 152 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 62 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 152 257 (accept_3_2 61 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 152 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 60 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 152 257 (Polychromatic418967fa.accept_10_9_2_7_1_1096 59 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 152 257 (accept_3_2 58 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 152 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 152 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 56 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 152 257 (accept_3_2 55 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 152 257 (Polychromatic418967fa.accept_10_4_2_7_1_373 54 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 152 257 (Polychromatic418967fa.accept_13_1_9_10_1_625 53 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 152 257 (accept_3_2 52 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 51 152 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 152 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 50 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 152 257 (accept_3_2 49 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 152 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 48 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 152 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 47 152 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 152 257 (accept_3_2 46 152 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 152 257
  (Polychromatic418967fa.accept_10_4_2_7_1_373 44 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 152 257 (accept_3_2 43 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 152 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 42 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 152 257 (Polychromatic418967fa.accept_16_9_8_1_1_1228 41 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 152 257 (accept_3_2 40 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 39 152 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 152 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 38 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 152 257 (accept_3_2 37 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 152 257 (Polychromatic418967fa.accept_16_4_8_1_1_5257 36 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 152 257 (Polychromatic418967fa.accept_10_5_2_7_1_345 35 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 152 257 (accept_3_2 34 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 152 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 152 257
  (Polychromatic418967fa.accept_13_6_9_10_1_1201 32 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 152 257 (accept_3_2 31 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 152 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 30 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 152 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 29 152 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 152 257 (accept_3_2 28 152 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 27 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 152 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 26 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 152 257 (accept_3_2 25 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 152 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 24 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 152 257 (Polychromatic418967fa.accept_16_7_8_1_1_3061 23 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 152 257 (accept_3_2 22 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 152 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 152 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 20 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 152 257 (accept_3_2 19 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 152 257 (Polychromatic418967fa.accept_17_1_16_2_1_1404 18 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 152 257 (Polychromatic418967fa.accept_14_3_12_5_1_153 17 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 152 257 (accept_3_2 16 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 15 152 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 152 257
  (Polychromatic418967fa.accept_10_4_2_7_1_373 14 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 152 257 (accept_3_2 13 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 152 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 12 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 152 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 11 152 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 152 257 (accept_3_2 10 152 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 152 257
  (Polychromatic418967fa.accept_17_8_16_2_1_10847 8 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 152 257 (accept_3_2 7 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  152 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 6 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 152 257 (Polychromatic418967fa.accept_10_5_2_7_1_345 5 152 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 152 257 (accept_3_2 4 152 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 152 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 3 152 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 152 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 2 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 152 257 (accept_3_2 1 152 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 152
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 107 151 257 (Eq.refl Bool.true) (allA_of_3_0 107 151 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 108 150 257 (Eq.refl Bool.true) (allA_succ_of_accept 107 150 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 107 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 150 257 (accept_3_2 106 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 150 257 (Polychromatic418967fa.accept_17_3_14_2_1_646 105 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 150 257 (Polychromatic418967fa.accept_24_8_6_17_1_5282 104 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 150 257 (accept_3_2 103 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 150 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 102 150
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 150 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 101 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 150 257 (accept_3_2 100 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 150 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 150 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 98 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 150 257 (accept_3_2 97 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 150 257 (Polychromatic418967fa.accept_11_8_7_4_1_3011 96 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 150 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 95 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 150 257 (accept_3_2 94 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 150 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 93 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 150 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 92 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 150 257 (accept_3_2 91 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 150 257 (Polychromatic418967fa.accept_13_12_7_10_1_2662 90 150 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 150 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 89 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 150 257 (accept_3_2 88 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 150 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 150 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 86 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 150 257 (accept_3_2 85 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 150 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 84 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 150 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 83 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 150 257 (accept_3_2 82 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 150 257 (Polychromatic418967fa.accept_13_3_7_10_1_668 81 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 150 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 80 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 150 257 (accept_3_2 79 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 150 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 78 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 150 257
  (Polychromatic418967fa.accept_13_12_7_10_1_2662 77 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 150 257 (accept_3_2 76 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 150 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 150 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 150 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 74 150 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 150 257 (accept_3_2 73 150 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 150 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 72
  150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 150 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 71 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 150 257 (accept_3_2 70 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 150 257 (Polychromatic418967fa.accept_11_3_7_4_1_1133 69 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 150 257 (Polychromatic418967fa.accept_13_3_7_10_1_668 68 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 150 257 (accept_3_2 67 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 150 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 66 150 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 150 257
  (Polychromatic418967fa.accept_7_2_3_5_1_34 65 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 150 257 (accept_3_2 64 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 150 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 150 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 62 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 150 257 (accept_3_2 61 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 150 257 (Polychromatic418967fa.accept_13_8_7_10_1_4362 60 150 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 150 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 150 257 (accept_3_2 58 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 150 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 57 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 150 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 56 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 150 257 (accept_3_2 55 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 150 257 (Polychromatic418967fa.accept_14_12_10_5_1_2712 54 150 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 150 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 53 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 150 257 (accept_3_2 52 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 150 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 150 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 50 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 150 257 (accept_3_2 49 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 150 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 48 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 150 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 150 257 (accept_3_2 46 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 150 257 (Polychromatic418967fa.accept_19_7_17_10_1_4630 45 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 150 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 44 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 150 257 (accept_3_2 43 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 150 257 (Polychromatic418967fa.accept_13_3_7_10_1_668 42 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 150 257
  (Polychromatic418967fa.accept_11_8_7_4_1_3011 41 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 150 257 (accept_3_2 40 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 150 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 150 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 38 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 150 257 (accept_3_2 37 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 150 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 36 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 150 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 150 257 (accept_3_2 34 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 150 257 (Polychromatic418967fa.accept_17_16_14_2_1_5841 33 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 150 257 (Polychromatic418967fa.accept_24_8_6_17_1_5282 32 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 150 257 (accept_3_2 31 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 150 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 30 150 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 150 257
  (Polychromatic418967fa.accept_7_1_3_5_1_33 29 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 150 257 (accept_3_2 28 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 150 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 150 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 26 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 150 257 (accept_3_2 25 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 150 257 (Polychromatic418967fa.accept_23_1_12_4_1_12486 24 150 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 150 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 150 257 (accept_3_2 22 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 150 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 21 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 150 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 20 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 150 257 (accept_3_2 19 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 150 257 (Polychromatic418967fa.accept_16_2_6_1_1_2069 18 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 150 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 17 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 150 257 (accept_3_2 16 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 150 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 150 257 (Polychromatic418967fa.accept_11_3_7_4_1_1133 14 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 150 257 (accept_3_2 13 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 150 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 12 150 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 150 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 11 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 150 257 (accept_3_2 10 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  150 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 9 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 150 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 8 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 150 257 (accept_3_2 7 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 150 257 (Polychromatic418967fa.accept_21_6_3_5_1_8198 6 150 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 150 257
  (Polychromatic418967fa.accept_16_5_6_1_1_2118 5 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 150 257 (accept_3_2 4 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  150 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 150 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 150 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 2 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 150 257 (accept_3_2 1 150 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 150
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 109 149 257 (Eq.refl Bool.true) (allA_succ_of_accept 108 149 257
  (Polychromatic418967fa.accept_7_3_2_5_1_147 108 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 149 257 (Polychromatic418967fa.accept_13_3_6_10_1_2658 107 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 149 257 (accept_3_2 106 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 105 149 257 (Polychromatic418967fa.accept_14_7_9_5_1_529 105 149 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 149 257
  (Polychromatic418967fa.accept_19_9_16_10_1_4701 104 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 149 257 (accept_3_2 103 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 102 149 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 102 149 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 149 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 101 149
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 149 257 (accept_3_2 100 149
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 149 257
  (Polychromatic418967fa.accept_19_4_16_10_1_2171 99 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 149 257 (Polychromatic418967fa.accept_10_8_9_7_1_1118 98 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 149 257 (accept_3_2 97 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 149 257 (Polychromatic418967fa.accept_13_5_6_10_1_2659 96 149
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 149 257
  (Polychromatic418967fa.accept_7_4_2_5_1_527 95 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 149 257 (accept_3_2 94 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 149 257 (Polychromatic418967fa.accept_13_2_6_10_1_2703 93 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 149 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 92 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 149 257 (accept_3_2 91 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 149 257 (Polychromatic418967fa.accept_11_2_6_4_1_3028 90 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 149 257
  (Polychromatic418967fa.accept_16_9_5_1_1_1259 89 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 149 257 (accept_3_2 88 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 149 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 87 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 149 257 (Polychromatic418967fa.accept_16_6_5_1_1_7761 86 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 149 257 (accept_3_2 85 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 149 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 84 149 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 149 257
  (Polychromatic418967fa.accept_13_5_6_10_1_2659 83 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 149 257 (accept_3_2 82 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 149 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 81 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 149 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 80 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 149 257 (accept_3_2 79 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 149 257 (Polychromatic418967fa.accept_10_8_9_7_1_1118 78 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 149 257
  (Polychromatic418967fa.accept_13_12_6_10_1_667 77 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 149 257 (accept_3_2 76 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 149 257 (Polychromatic418967fa.accept_17_7_13_2_1_10840 75 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 149 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 74 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 149 257 (accept_3_2 73 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 149 257 (Polychromatic418967fa.accept_10_2_9_7_1_720 72 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 149 257
  (Polychromatic418967fa.accept_21_8_2_5_1_8163 71 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 149 257 (accept_3_2 70 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 149 257 (Polychromatic418967fa.accept_13_4_6_10_1_1199 69 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 149 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 68 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 149 257 (accept_3_2 67 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 149 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 66 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 149 257
  (Polychromatic418967fa.accept_15_5_14_2_1_1876 65 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 149 257 (accept_3_2 64 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 149 257 (Polychromatic418967fa.accept_14_7_9_5_1_529 63 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 149 257 (Polychromatic418967fa.accept_10_2_9_7_1_720 62 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 149 257 (accept_3_2 61 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 149 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 60 149 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 149 257
  (Polychromatic418967fa.accept_7_3_2_5_1_147 59 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 149 257 (accept_3_2 58 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 149 257 (Polychromatic418967fa.accept_11_2_6_4_1_3028 57 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 149 257 (Polychromatic418967fa.accept_13_4_6_10_1_1199 56 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 149 257 (accept_3_2 55 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 149 257 (Polychromatic418967fa.accept_13_2_6_10_1_2703 54 149
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 149 257
  (Polychromatic418967fa.accept_7_4_2_5_1_527 53 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 149 257 (accept_3_2 52 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 149 257 (Polychromatic418967fa.accept_13_12_6_10_1_667 51 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 149 257 (Polychromatic418967fa.accept_15_5_14_2_1_1876 50 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 149 257 (accept_3_2 49 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 149 257 (Polychromatic418967fa.accept_10_8_9_7_1_1118 48 149
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 149 257
  (Polychromatic418967fa.accept_16_15_5_1_1_7724 47 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 149 257 (accept_3_2 46 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 149 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 45 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 149 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 44 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 149 257 (accept_3_2 43 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 149 257 (Polychromatic418967fa.accept_10_2_9_7_1_720 42 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 149 257
  (Polychromatic418967fa.accept_13_2_6_10_1_2703 41 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 149 257 (accept_3_2 40 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 149 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 39 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 149 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 38 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 149 257 (accept_3_2 37 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 149 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 36 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 149 257
  (Polychromatic418967fa.accept_11_2_6_4_1_3028 35 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 149 257 (accept_3_2 34 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 149 257 (Polychromatic418967fa.accept_15_3_14_2_1_1888 33 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 149 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 32 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 149 257 (accept_3_2 31 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 149 257 (Polychromatic418967fa.accept_13_4_6_10_1_1199 30 149 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 149 257
  (Polychromatic418967fa.accept_13_3_6_10_1_2658 29 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 149 257 (accept_3_2 28 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 149 257 (Polychromatic418967fa.accept_15_12_14_2_1_3794 27 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 149 257 (Polychromatic418967fa.accept_19_7_16_10_1_2172 26 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 149 257 (accept_3_2 25 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 149 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 24 149 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 149 257
  (Polychromatic418967fa.accept_17_6_13_2_1_4549 23 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 149 257 (accept_3_2 22 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 149 257 (Polychromatic418967fa.accept_14_7_9_5_1_529 21 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 149 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 20 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 149 257 (accept_3_2 19 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 149 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 18 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 149 257
  (Polychromatic418967fa.accept_7_3_2_5_1_147 17 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 149 257 (accept_3_2 16 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 149 257 (Polychromatic418967fa.accept_13_2_6_10_1_2703 15 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 149 257 (Polychromatic418967fa.accept_24_14_5_17_1_15692 14 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 149 257 (accept_3_2 13 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 149 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 12 149 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 149 257
  (Polychromatic418967fa.accept_7_4_2_5_1_527 11 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 149 257 (accept_3_2 10 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  149 257 (Polychromatic418967fa.accept_13_9_6_10_1_666 9 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 149 257 (Polychromatic418967fa.accept_10_8_9_7_1_1118 8 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 149 257 (accept_3_2 7 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 149 257 (Polychromatic418967fa.accept_16_6_5_1_1_7761 6 149 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 149 257
  (Polychromatic418967fa.accept_13_5_6_10_1_2659 5 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 149 257 (accept_3_2 4 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  149 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 3 149 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 149 257 (Polychromatic418967fa.accept_10_2_9_7_1_720 2 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 149 257 (accept_3_2 1 149 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 149
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 110 148 257 (Eq.refl Bool.true) (allA_of_3_0 110 148 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 111 147 257 (Eq.refl Bool.true) (allA_succ_of_accept 110 147 257 (Polychromatic418967fa.accept_4_2_3_1_1_2
  110 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 147 257 (accept_3_2
  109 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 147 257
  (Polychromatic418967fa.accept_15_3_12_2_1_507 108 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 147 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 107 147 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 147 257 (accept_3_2 106 147 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 147 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 105 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 147 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 104 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 147 257 (accept_3_2 103 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 147 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 147 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 101 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 147 257 (accept_3_2 100 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 147 257 (Polychromatic418967fa.accept_13_8_4_10_1_4358 99 147
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 147 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 98 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 147 257 (accept_3_2 97 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 147 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 96 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 147 257 (Polychromatic418967fa.accept_15_5_12_2_1_2820 95 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 147 257 (accept_3_2 94 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 147 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 93 147
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 147 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 92 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 147 257 (accept_3_2 91 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 147 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 147 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 89 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 147 257 (accept_3_2 88 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 147 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 87 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 147 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 86 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 147 257 (accept_3_2 85 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 147 257 (Polychromatic418967fa.accept_13_6_4_10_1_660 84 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 147 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 83 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 147 257 (accept_3_2 82 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 147 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 81 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 147 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 80 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 147 257 (accept_3_2 79 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 147 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 147 257 (Polychromatic418967fa.accept_16_13_3_1_1_2100 77 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 147 257 (accept_3_2 76 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 147 257 (Polychromatic418967fa.accept_19_18_14_10_1_10403 75
  147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 147 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 147 257 (accept_3_2 73 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 147 257 (Polychromatic418967fa.accept_13_7_4_10_1_2675 72 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 147 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 71 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 147 257 (accept_3_2 70 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 147 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 69 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 147 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 68 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 147 257 (accept_3_2 67 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 147 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 147 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 65 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 147 257 (accept_3_2 64 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 147 257 (Polychromatic418967fa.accept_13_11_4_10_1_3440 63 147 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 147 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 147 257 (accept_3_2 61 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 147 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 60 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 147 257 (Polychromatic418967fa.accept_13_7_4_10_1_2675 59 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 147 257 (accept_3_2 58 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 147 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 57 147
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 147 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 56 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 147 257 (accept_3_2 55 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 147 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 147 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 53 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 147 257 (accept_3_2 52 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 147 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 51 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 147 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 147 257 (accept_3_2 49 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 147 257 (Polychromatic418967fa.accept_15_3_12_2_1_507 48 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 147 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 47 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 147 257 (accept_3_2 46 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 147 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 45 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 147 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 44 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 147 257 (accept_3_2 43 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 147 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 147 257 (Polychromatic418967fa.accept_23_18_9_4_1_12467 41 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 147 257 (accept_3_2 40 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 147 257 (Polychromatic418967fa.accept_19_1_14_10_1_4619 39 147
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 147 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 147 257 (accept_3_2 37 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 147 257 (Polychromatic418967fa.accept_15_6_12_2_1_2803 36 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 147 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 35 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 147 257 (accept_3_2 34 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 147 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 33 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 147 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 32 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 147 257 (accept_3_2 31 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 147 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 147 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 29 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 147 257 (accept_3_2 28 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 147 257 (Polychromatic418967fa.accept_13_1_4_10_1_622 27 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 147 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 147 257 (accept_3_2 25 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 147 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 24 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 147 257 (Polychromatic418967fa.accept_14_9_7_5_1_1105 23 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 147 257 (accept_3_2 22 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 147 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 21 147
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 147 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 20 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 147 257 (accept_3_2 19 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 147 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 147 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 17 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 147 257 (accept_3_2 16 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 147 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 15 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 147 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 147 257 (accept_3_2 13 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 147 257 (Polychromatic418967fa.accept_14_12_7_5_1_1107 12 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 147 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 11 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 147 257 (accept_3_2 10 147 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 147 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 9 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 147 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 8 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 147 257 (accept_3_2 7 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  147 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 147 257 (Polychromatic418967fa.accept_13_5_4_10_1_1244 5 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 147 257 (accept_3_2 4 147 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 147 257 (Polychromatic418967fa.accept_15_3_12_2_1_507 3 147 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 147 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 147 257 (accept_3_2 1 147 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 147
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 112 146 257 (Eq.refl Bool.true) (allA_succ_of_accept 111 146 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 111 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 146 257 (Polychromatic418967fa.accept_13_6_3_10_1_698 110 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 146 257 (accept_3_2 109 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 108 146 257 (Polychromatic418967fa.accept_16_12_2_1_1_1215 108 146 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 146 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 107 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 146 257 (accept_3_2 106 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 146 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 105 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 146 257 (Polychromatic418967fa.accept_12_8_2_5_1_844 104 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 146 257 (accept_3_2 103 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 146 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 102 146
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 146 257
  (Polychromatic418967fa.accept_10_1_6_7_1_710 101 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 146 257 (accept_3_2 100 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 146 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 146 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 98 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 146 257 (accept_3_2 97 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 146 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 96 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 146 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 95 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 146 257 (accept_3_2 94 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 146 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 146 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 92 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 146 257 (accept_3_2 91 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 146 257 (Polychromatic418967fa.accept_21_6_20_5_1_12663 90 146 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 146 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 89 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 146 257 (accept_3_2 88 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 146 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 146 257 (Polychromatic418967fa.accept_16_6_2_1_1_4081 86 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 146 257 (accept_3_2 85 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 146 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 84 146 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 146 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 83 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 146 257 (accept_3_2 82 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 146 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 146 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 80 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 146 257 (accept_3_2 79 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 146 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 78 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 146 257
  (Polychromatic418967fa.accept_19_1_13_10_1_4663 77 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 146 257 (accept_3_2 76 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 146 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 146 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 146 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 74 146 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 146 257 (accept_3_2 73 146 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 146 257 (Polychromatic418967fa.accept_13_7_3_10_1_656
  72 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 146 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 71 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 146 257 (accept_3_2 70 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 146 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 146 257 (Polychromatic418967fa.accept_12_8_2_5_1_844 68 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 146 257 (accept_3_2 67 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 146 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 66 146 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 146 257
  (Polychromatic418967fa.accept_15_5_11_2_1_1095 65 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 146 257 (accept_3_2 64 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 146 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 146 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 62 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 146 257 (accept_3_2 61 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 146 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 60 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 146 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 146 257 (accept_3_2 58 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 146 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 146 257 (Polychromatic418967fa.accept_12_8_2_5_1_844 56 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 146 257 (accept_3_2 55 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 146 257 (Polychromatic418967fa.accept_13_2_3_10_1_658 54 146
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 146 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 53 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 146 257 (accept_3_2 52 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 146 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 146 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 50 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 146 257 (accept_3_2 49 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 146 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 48 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 146 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 146 257 (accept_3_2 46 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 146 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 146 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 44 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 146 257 (accept_3_2 43 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 146 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 42 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 146 257
  (Polychromatic418967fa.accept_10_1_6_7_1_710 41 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 146 257 (accept_3_2 40 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 146 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 146 257 (Polychromatic418967fa.accept_16_6_2_1_1_4081 38 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 146 257 (accept_3_2 37 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 146 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 36 146 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 146 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 146 257 (accept_3_2 34 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 146 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 146 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 32 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 146 257 (accept_3_2 31 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 146 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 30 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 146 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 29 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 146 257 (accept_3_2 28 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 146 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 146 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 26 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 146 257 (accept_3_2 25 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 146 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 24 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 146 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 146 257 (accept_3_2 22 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 146 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 146 257 (Polychromatic418967fa.accept_12_8_2_5_1_844 20 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 146 257 (accept_3_2 19 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 146 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 18 146 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 146 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 17 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 146 257 (accept_3_2 16 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 146 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 146 257 (Polychromatic418967fa.accept_21_14_20_5_1_12664 14 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 146 257 (accept_3_2 13 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 146 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 12 146 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 146 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 11 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 146 257 (accept_3_2 10 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  146 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 146 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 8 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 146 257 (accept_3_2 7 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 146 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 6 146 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 146 257
  (Polychromatic418967fa.accept_15_5_11_2_1_1095 5 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 146 257 (accept_3_2 4 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  146 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 146 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 146 257 (Polychromatic418967fa.accept_13_2_3_10_1_658 2 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 146 257 (accept_3_2 1 146 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 146
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 113 145 257 (Eq.refl Bool.true) (allA_of_3_0 113 145 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 114 144 257 (Eq.refl Bool.true) (allA_succ_of_accept 113 144 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 113 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 144 257 (accept_3_2 112 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 144 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 111 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 144 257 (Polychromatic418967fa.accept_19_15_11_10_1_2206 110 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 144 257 (accept_3_2 109 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 144 257 (Polychromatic418967fa.accept_13_4_1_10_1_693 108 144
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 144 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 107 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 144 257 (accept_3_2 106 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 144 257 (Polychromatic418967fa.accept_25_5_19_7_1_15691 105 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 104 144 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 104 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 144 257 (accept_3_2 103 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 144 257 (Polychromatic418967fa.accept_10_2_4_7_1_352 102 144
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 144 257
  (Polychromatic418967fa.accept_10_1_4_7_1_374 101 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 144 257 (accept_3_2 100 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 144 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 99 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 144 257 (Polychromatic418967fa.accept_15_8_9_2_1_1897 98 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 144 257 (accept_3_2 97 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 144 257 (Polychromatic418967fa.accept_11_8_1_4_1_2318 96 144
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 144 257
  (Polychromatic418967fa.accept_13_4_1_10_1_693 95 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 144 257 (accept_3_2 94 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 144 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 93 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 144 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 92 144 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 144 257 (accept_3_2 91 144 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 144 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 90 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 144 257
  (Polychromatic418967fa.accept_13_11_1_10_1_648 89 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 144 257 (accept_3_2 88 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 144 257 (Polychromatic418967fa.accept_13_9_1_10_1_647 87 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 144 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 86 144 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 144 257 (accept_3_2 85 144 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 144 257 (Polychromatic418967fa.accept_17_16_8_2_1_5890 84 144 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 144 257
  (Polychromatic418967fa.accept_7_6_4_5_1_314 83 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 144 257 (accept_3_2 82 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 144 257 (Polychromatic418967fa.accept_10_1_4_7_1_374 81 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 144 257 (Polychromatic418967fa.accept_22_14_12_15_1_11098 80 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 144 257 (accept_3_2 79 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 144 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 78 144 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 144 257
  (Polychromatic418967fa.accept_19_1_11_10_1_10401 77 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 144 257 (accept_3_2 76 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 144 257 (Polychromatic418967fa.accept_19_18_11_10_1_7379 75 144 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 144 257 (Polychromatic418967fa.accept_11_8_1_4_1_2318
  74 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 144 257 (accept_3_2 73
  144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 144 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 72 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 144 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 71 144 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 144 257 (accept_3_2 70 144 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 144 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 69 144 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 144 257 (Polychromatic418967fa.accept_15_8_9_2_1_1897
  68 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 144 257 (accept_3_2 67
  144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 144 257
  (Polychromatic418967fa.accept_21_3_18_5_1_8211 66 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 144 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 65 144 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 144 257 (accept_3_2 64 144 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 144 257 (Polychromatic418967fa.accept_10_3_4_7_1_353 63 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 144 257
  (Polychromatic418967fa.accept_7_6_4_5_1_314 62 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 144 257 (accept_3_2 61 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 144 257 (Polychromatic418967fa.accept_19_3_11_10_1_2184 60 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 144 257 (Polychromatic418967fa.accept_19_2_11_10_1_10383 59 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 144 257 (accept_3_2 58 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 144 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 57 144 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 144 257
  (Polychromatic418967fa.accept_13_4_1_10_1_693 56 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 144 257 (accept_3_2 55 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 144 257 (Polychromatic418967fa.accept_21_12_18_5_1_14149 54 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 53 144 257 (Polychromatic418967fa.accept_10_3_4_7_1_353 53 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 144 257 (accept_3_2 52 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 144 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 51 144 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 144 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 50 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 144 257 (accept_3_2 49 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 144 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 48 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 144 257 (Polychromatic418967fa.accept_20_7_4_17_1_4132 47 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 144 257 (accept_3_2 46 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 144 257 (Polychromatic418967fa.accept_17_11_8_2_1_3398 45 144
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 144 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 44 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 144 257 (accept_3_2 43 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 144 257 (Polychromatic418967fa.accept_10_2_4_7_1_352 42 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 144 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 41 144 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 144 257 (accept_3_2 40 144 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 144 257 (Polychromatic418967fa.accept_19_1_11_10_1_10401 39 144 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 144 257
  (Polychromatic418967fa.accept_15_8_9_2_1_1897 38 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 144 257 (accept_3_2 37 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 144 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 36 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 144 257 (Polychromatic418967fa.accept_13_9_1_10_1_647 35 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 144 257 (accept_3_2 34 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 144 257 (Polychromatic418967fa.accept_10_3_4_7_1_353 33 144
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 144 257
  (Polychromatic418967fa.accept_10_2_4_7_1_352 32 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 144 257 (accept_3_2 31 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 144 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 30 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 144 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 29 144 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 144 257 (accept_3_2 28 144 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 144 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 27 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 144 257
  (Polychromatic418967fa.accept_15_11_9_2_1_4780 26 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 144 257 (accept_3_2 25 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 144 257 (Polychromatic418967fa.accept_13_11_1_10_1_648 24 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 144 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 23 144 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 144 257 (accept_3_2 22 144 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 144 257 (Polychromatic418967fa.accept_10_1_4_7_1_374 21 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 144 257
  (Polychromatic418967fa.accept_7_6_4_5_1_314 20 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 144 257 (accept_3_2 19 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 144 257 (Polychromatic418967fa.accept_19_18_11_10_1_7379 18 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 17 144 257 (Polychromatic418967fa.accept_13_4_1_10_1_693 17 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 144 257 (accept_3_2 16 144 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 144 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 15 144 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 144 257
  (Polychromatic418967fa.accept_21_14_18_5_1_8196 14 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 144 257 (accept_3_2 13 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 144 257 (Polychromatic418967fa.accept_10_2_4_7_1_352 12 144 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 144 257 (Polychromatic418967fa.accept_10_1_4_7_1_374 11 144
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 144 257 (accept_3_2 10 144
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 144 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 9 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 144 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 8 144 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 144 257 (accept_3_2 7 144 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 144 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 6 144 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 144 257
  (Polychromatic418967fa.accept_19_5_11_10_1_3347 5 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 144 257 (accept_3_2 4 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  144 257 (Polychromatic418967fa.accept_10_3_4_7_1_353 3 144 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 144 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 2 144 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 144 257 (accept_3_2 1 144 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 144
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 115 143 257 (Eq.refl Bool.true) (allA_succ_of_accept 114 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2
  114 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 143 257
  (Polychromatic418967fa.accept_7_1_3_5_1_33 113 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 143 257 (accept_3_2 112 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 143 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 111 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 110 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 143 257 (accept_3_2 109 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 108 143 257 (Polychromatic418967fa.accept_25_8_18_7_1_15690 108 143 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 143 257
  (Polychromatic418967fa.accept_7_2_3_5_1_34 107 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 143 257 (accept_3_2 106 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 143 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 105 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 143 257 (Polychromatic418967fa.accept_10_4_3_7_1_1110 104 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 143 257 (accept_3_2 103 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 143 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 143 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 101 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 143 257 (accept_3_2 100 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 143 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 99 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 98 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 143 257 (accept_3_2 97 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 143 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 96 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 143 257
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 95 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 143 257 (accept_3_2 94 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 143 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 93 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 143 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 92 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 143 257 (accept_3_2 91 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 143 257
  (Polychromatic418967fa.accept_22_1_11_15_1_6075 89 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 143 257 (accept_3_2 88 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 87 143 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 87 143 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 86 143 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 143 257 (accept_3_2 85 143 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 143 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 84
  143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 143 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 83 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 143 257 (accept_3_2 82 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 143 257 (Polychromatic418967fa.accept_15_6_8_2_1_104 81 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 143 257 (Polychromatic418967fa.accept_17_12_7_2_1_4561 80 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 143 257 (accept_3_2 79 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 143 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 143 257
  (Polychromatic418967fa.accept_17_9_7_2_1_2347 77 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 143 257 (accept_3_2 76 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 143 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 75 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 74 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 143 257 (accept_3_2 73 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 143 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 72 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 143 257
  (Polychromatic418967fa.accept_7_1_3_5_1_33 71 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 143 257 (accept_3_2 70 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 143 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 69 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 143 257 (Polychromatic418967fa.accept_14_12_3_5_1_1868 68 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 143 257 (accept_3_2 67 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 143 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 143 257
  (Polychromatic418967fa.accept_7_2_3_5_1_34 65 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 143 257 (accept_3_2 64 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 143 257 (Polychromatic418967fa.accept_17_12_7_2_1_4561 63 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 143 257 (accept_3_2 61 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 143 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 60 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 143 257
  (Polychromatic418967fa.accept_16_11_15_1_1_2074 59 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 143 257 (accept_3_2 58 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 143 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 57 143 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 143 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 56 143 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 143 257 (accept_3_2 55 143 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 54
  143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 143 257
  (Polychromatic418967fa.accept_16_5_15_1_1_2113 53 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 143 257 (accept_3_2 52 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 143 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 51 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 143 257 (accept_3_2 49 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 143 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 48 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 143 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 47 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 143 257 (accept_3_2 46 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 143 257 (Polychromatic418967fa.accept_10_5_3_7_1_1108 45 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 143 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 44 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 143 257 (accept_3_2 43 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 143 257
  (Polychromatic418967fa.accept_31_10_19_9_1_15689 41 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 143 257 (accept_3_2 40 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 143 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 39 143 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 143 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 143 257 (accept_3_2 37 143 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 143 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 36
  143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 143 257
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 35 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 143 257 (accept_3_2 34 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 143 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 33 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 143 257 (Polychromatic418967fa.accept_17_15_7_2_1_2303 32 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 143 257 (accept_3_2 31 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 143 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 143 257
  (Polychromatic418967fa.accept_7_1_3_5_1_33 29 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 143 257 (accept_3_2 28 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 143 257 (Polychromatic418967fa.accept_16_11_15_1_1_2074 27 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 143 257 (accept_3_2 25 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 143 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 24 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 143 257
  (Polychromatic418967fa.accept_7_2_3_5_1_34 23 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 143 257 (accept_3_2 22 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 143 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 21 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 143 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 20 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 143 257 (accept_3_2 19 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 143 257
  (Polychromatic418967fa.accept_22_17_11_15_1_15688 17 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 143 257 (accept_3_2 16 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 143 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 15 143 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 14 143 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 143 257 (accept_3_2 13 143 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 143 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 12
  143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 143 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 11 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 143 257 (accept_3_2 10 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  143 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 9 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 143 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 8 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 143 257 (accept_3_2 7 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 143 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 143 257
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 5 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 143 257 (accept_3_2 4 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  143 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 3 143 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 143 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 143 257 (accept_3_2 1 143 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 143
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 116 142 257 (Eq.refl Bool.true) (allA_of_3_0 116 142 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 117 141 257 (Eq.refl Bool.true) (allA_succ_of_accept 116 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 116 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 141 257 (accept_3_2 115 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 141 257 (Polychromatic418967fa.accept_10_4_1_7_1_371 114 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 141 257 (Polychromatic418967fa.accept_15_8_6_2_1_1128 113 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 141 257 (accept_3_2 112 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 141 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 111 141
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 110 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 141 257 (accept_3_2 109 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 141 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 108 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 141 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 107 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 141 257 (accept_3_2 106 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 141 257 (Polychromatic418967fa.accept_13_1_11_10_1_1258 105
  141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 104 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 141 257 (accept_3_2 103 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 141 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 102 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 141 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 101 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 141 257 (accept_3_2 100 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 141 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 99 141
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 98 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 141 257 (accept_3_2 97 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 141 257 (Polychromatic418967fa.accept_10_6_1_7_1_342 96 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 141 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 95 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 141 257 (accept_3_2 94 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 141 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 93 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 92 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 141 257 (accept_3_2 91 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 141 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 90 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 141 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 89 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 141 257 (accept_3_2 88 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 141 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 87 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 86 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 141 257 (accept_3_2 85 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 141 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 84 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 141 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 83 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 141 257 (accept_3_2 82 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 141 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 81 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 80 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 141 257 (accept_3_2 79 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 141 257 (Polychromatic418967fa.accept_16_14_13_1_1_5278 78 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 141 257 (Polychromatic418967fa.accept_13_12_11_10_1_2711 77 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 141 257 (accept_3_2 76 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 141 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 75 141 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 74 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 141 257 (accept_3_2 73 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 141 257 (Polychromatic418967fa.accept_15_12_6_2_1_2760 72 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 141 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 71 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 141 257 (accept_3_2 70 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 141 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 69 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 68 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 141 257 (accept_3_2 67 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 141 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 66 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 141 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 65 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 141 257 (accept_3_2 64 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 141 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 63 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 62 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 141 257 (accept_3_2 61 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 141 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 60 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 141 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 59 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 141 257 (accept_3_2 58 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 141 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 57 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 56 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 141 257 (accept_3_2 55 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 141 257 (Polychromatic418967fa.accept_10_4_1_7_1_371 54 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 141 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 53 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 141 257 (accept_3_2 52 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 141 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 51 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 50 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 141 257 (accept_3_2 49 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 141 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 48 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 141 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 47 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 141 257 (accept_3_2 46 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 141 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 45 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 44 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 141 257 (accept_3_2 43 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 141 257 (Polychromatic418967fa.accept_13_3_11_10_1_2647 42 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 141 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 41 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 141 257 (accept_3_2 40 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 141 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 39 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 38 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 141 257 (accept_3_2 37 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 141 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 36 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 141 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 35 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 141 257 (accept_3_2 34 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 141 257 (Polychromatic418967fa.accept_17_16_5_2_1_9724 33 141 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 32 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 141 257 (accept_3_2 31 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 141 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 30 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 141 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 29 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 141 257 (accept_3_2 28 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 141 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 27 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 26 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 141 257 (accept_3_2 25 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 141 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 24 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 141 257 (Polychromatic418967fa.accept_15_8_6_2_1_1128 23 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 141 257 (accept_3_2 22 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 141 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 21 141 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 20 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 141 257 (accept_3_2 19 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 141 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 18 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 141 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 17 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 141 257 (accept_3_2 16 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 141 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 15 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 14 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 141 257 (accept_3_2 13 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 141 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 12 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 141 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 11 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 141 257 (accept_3_2 10 141 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 141 257 (Polychromatic418967fa.accept_16_9_13_1_1_3069 9 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 8 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 141 257 (accept_3_2 7 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  141 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 6 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 141 257 (Polychromatic418967fa.accept_16_5_13_1_1_2084 5 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 141 257 (accept_3_2 4 141 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 141 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 3 141 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 141 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 2 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 141 257 (accept_3_2 1 141 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 141
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 118 140 257 (Eq.refl Bool.true) (allA_succ_of_accept 117 140 257
  (Polychromatic418967fa.accept_6_3_2_5_1_32 117 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 116 140 257 (Polychromatic418967fa.accept_15_11_5_2_1_520 116 140 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 140 257 (accept_3_2 115 140 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 114 140 257 (Polychromatic418967fa.accept_16_2_12_1_1_3086 114 140 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 140 257
  (Polychromatic418967fa.accept_19_18_7_10_1_9001 113 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 112 140 257 (accept_3_2 112 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 111 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 111 140 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 140 257 (Polychromatic418967fa.accept_12_2_8_5_1_408 110 140
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 140 257 (accept_3_2 109 140
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 140 257
  (Polychromatic418967fa.accept_15_3_5_2_1_2816 108 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 140 257 (Polychromatic418967fa.accept_16_11_12_1_1_3001 107 140 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 140 257 (accept_3_2 106 140 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 105 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 105 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 140 257
  (Polychromatic418967fa.accept_15_14_5_2_1_4761 104 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 140 257 (accept_3_2 103 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 102 140 257 (Polychromatic418967fa.accept_15_12_5_2_1_2786 102 140 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 140 257 (Polychromatic418967fa.accept_8_5_4_1_1_111
  101 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 140 257 (accept_3_2
  100 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 140 257
  (Polychromatic418967fa.accept_6_3_2_5_1_32 99 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 140 257 (Polychromatic418967fa.accept_12_2_8_5_1_408 98 140 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 140 257 (accept_3_2 97 140 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 140 257 (Polychromatic418967fa.accept_19_1_7_10_1_8926 96 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 140 257
  (Polychromatic418967fa.accept_11_7_8_4_1_718 95 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 140 257 (accept_3_2 94 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 140 257 (Polychromatic418967fa.accept_19_16_7_10_1_7456 92 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 140 257 (accept_3_2 91 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 140 257 (Polychromatic418967fa.accept_19_14_7_10_1_11670 90
  140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 140 257
  (Polychromatic418967fa.accept_11_1_8_4_1_717 89 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 140 257 (accept_3_2 88 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 87 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 140 257 (Polychromatic418967fa.accept_12_2_8_5_1_408 86 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 140 257 (accept_3_2 85 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 140 257 (Polychromatic418967fa.accept_11_7_8_4_1_718 84 140
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 140 257
  (Polychromatic418967fa.accept_17_15_4_2_1_8419 83 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 140 257 (accept_3_2 82 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 140 257 (Polychromatic418967fa.accept_17_12_4_2_1_7116 80 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 140 257 (accept_3_2 79 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 140 257 (Polychromatic418967fa.accept_11_1_8_4_1_717 78 140
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 140 257
  (Polychromatic418967fa.accept_8_5_4_1_1_111 77 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 140 257 (accept_3_2 76 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 75 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 140 257 (Polychromatic418967fa.accept_12_2_8_5_1_408 74 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 140 257 (accept_3_2 73 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 140 257 (Polychromatic418967fa.accept_15_12_5_2_1_2786 72 140
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 140 257
  (Polychromatic418967fa.accept_15_11_5_2_1_520 71 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 140 257 (accept_3_2 70 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 140 257 (Polychromatic418967fa.accept_16_4_12_1_1_1204 68 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 140 257 (accept_3_2 67 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 140 257 (Polychromatic418967fa.accept_16_2_12_1_1_3086 66 140
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 140 257
  (Polychromatic418967fa.accept_18_11_14_5_1_3951 65 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 140 257 (accept_3_2 64 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 63 140 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 140 257 (Polychromatic418967fa.accept_11_7_8_4_1_718 62 140
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 140 257 (accept_3_2 61 140
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 140 257
  (Polychromatic418967fa.accept_17_9_4_2_1_2298 60 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 140 257 (Polychromatic418967fa.accept_15_14_5_2_1_4761 59 140 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 140 257 (accept_3_2 58 140 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 140 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 140 257 (Polychromatic418967fa.accept_11_1_8_4_1_717
  56 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 140 257 (accept_3_2 55
  140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 140 257
  (Polychromatic418967fa.accept_19_16_7_10_1_7456 54 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 140 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 53 140 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 140 257 (accept_3_2 52 140 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 51 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 140 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 50 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 140 257 (accept_3_2 49 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 140 257 (Polychromatic418967fa.accept_15_3_5_2_1_2816 48 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 140 257 (Polychromatic418967fa.accept_18_11_14_5_1_3951 47 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 140 257 (accept_3_2 46 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 140 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 140 257
  (Polychromatic418967fa.accept_15_14_5_2_1_4761 44 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 140 257 (accept_3_2 43 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 140 257 (Polychromatic418967fa.accept_15_12_5_2_1_2786 42 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 140 257 (Polychromatic418967fa.accept_15_11_5_2_1_520 41 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 140 257 (accept_3_2 40 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 39 140 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 140 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 38 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 140 257 (accept_3_2 37 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 140 257 (Polychromatic418967fa.accept_16_4_12_1_1_1204 36 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 140 257 (Polychromatic418967fa.accept_19_16_7_10_1_7456 35 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 140 257 (accept_3_2 34 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 140 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 140 257
  (Polychromatic418967fa.accept_17_15_4_2_1_8419 32 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 140 257 (accept_3_2 31 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 140 257 (Polychromatic418967fa.accept_21_9_14_5_1_8160 30 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 140 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 29 140 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 140 257 (accept_3_2 28 140 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 27 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 140 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 26 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 140 257 (accept_3_2 25 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 140 257 (Polychromatic418967fa.accept_16_8_12_1_1_7720 24 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 140 257 (Polychromatic418967fa.accept_11_1_8_4_1_717 23 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 140 257 (accept_3_2 22 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 140 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 140 257
  (Polychromatic418967fa.accept_16_4_12_1_1_1204 20 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 140 257 (accept_3_2 19 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 140 257 (Polychromatic418967fa.accept_11_7_8_4_1_718 18 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 140 257 (Polychromatic418967fa.accept_19_17_7_10_1_1171 17 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 140 257 (accept_3_2 16 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 15 140 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 140 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 14 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 140 257 (accept_3_2 13 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 140 257 (Polychromatic418967fa.accept_11_1_8_4_1_717 12 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 140 257 (Polychromatic418967fa.accept_15_11_5_2_1_520 11 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 140 257 (accept_3_2 10 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 140 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 140 257
  (Polychromatic418967fa.accept_16_8_12_1_1_7720 8 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 140 257 (accept_3_2 7 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  140 257 (Polychromatic418967fa.accept_17_6_4_2_1_5889 6 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 140 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 5 140 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 140 257 (accept_3_2 4 140 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 140 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 3 140 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 140 257
  (Polychromatic418967fa.accept_12_2_8_5_1_408 2 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 140 257 (accept_3_2 1 140 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 140
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 119 139 257 (Eq.refl Bool.true) (allA_of_3_0 119 139 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 120 138 257 (Eq.refl Bool.true) (allA_succ_of_accept 119 138 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 119 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 138 257 (accept_3_2 118 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 138 257 (Polychromatic418967fa.accept_15_12_3_2_1_2756 117 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 116 138 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 116 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 138 257 (accept_3_2 115 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 138 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 114 138
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 138 257
  (Polychromatic418967fa.accept_19_18_5_10_1_2175 113 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 112 138 257 (accept_3_2 112 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 111 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 111 138 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 138 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 110 138
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 138 257 (accept_3_2 109 138
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 138 257
  (Polychromatic418967fa.accept_13_4_8_10_1_671 108 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 107 138 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 138 257 (accept_3_2 106 138 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 138 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 105 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 138 257
  (Polychromatic418967fa.accept_15_14_3_2_1_2811 104 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 138 257 (accept_3_2 103 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 102 138 257 (Polychromatic418967fa.accept_13_11_8_10_1_676 102 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 138 257 (Polychromatic418967fa.accept_9_2_3_5_1_60
  101 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 138 257 (accept_3_2
  100 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 138 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 99 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 138 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 98 138 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 138 257 (accept_3_2 97 138 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 138 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 96 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 95
  138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 138 257 (accept_3_2 94
  138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 138 257
  (Polychromatic418967fa.accept_13_2_8_10_1_1902 93 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 138 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 92 138 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 138 257 (accept_3_2 91 138 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 138 257 (Polychromatic418967fa.accept_11_2_6_4_1_3028 90 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 138 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 89 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 138 257 (accept_3_2 88 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 138 257 (Polychromatic418967fa.accept_25_11_13_7_1_15687 86 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 138 257 (accept_3_2 85 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 138 257 (Polychromatic418967fa.accept_19_8_5_10_1_7373 84 138
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 138 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 83 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 138 257 (accept_3_2 82 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 138 257 (Polychromatic418967fa.accept_18_9_12_5_1_864 81 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 138 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 80 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 138 257 (accept_3_2 79 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 138 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 78 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 138 257
  (Polychromatic418967fa.accept_13_12_8_10_1_1879 77 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 138 257 (accept_3_2 76 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 138 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 138 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 74 138 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 138 257 (accept_3_2 73 138 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 138 257
  (Polychromatic418967fa.accept_13_7_8_10_1_2663 72 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 138 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 138 257 (accept_3_2 70 138 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 138 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 69 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 138 257 (Polychromatic418967fa.accept_11_2_6_4_1_3028
  68 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 138 257 (accept_3_2 67
  138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 138 257
  (Polychromatic418967fa.accept_14_10_12_5_1_3466 66 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 138 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 65 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 138 257 (accept_3_2 64 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 138 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 62 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 138 257 (accept_3_2 61 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 138 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 60 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 138 257 (accept_3_2 58 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 138 257 (Polychromatic418967fa.accept_11_2_6_4_1_3028 57 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 138 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 56 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 138 257 (accept_3_2 55 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 138 257 (Polychromatic418967fa.accept_13_2_8_10_1_1902 54 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 138 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 53 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 138 257 (accept_3_2 52 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 138 257
  (Polychromatic418967fa.accept_13_11_8_10_1_676 50 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 138 257 (accept_3_2 49 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 138 257 (Polychromatic418967fa.accept_21_6_12_5_1_6593 48 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 138 257 (accept_3_2 46 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 138 257 (Polychromatic418967fa.accept_10_5_8_7_1_2174 45 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 138 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 44 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 138 257 (accept_3_2 43 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 138 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 42 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 138 257 (Polychromatic418967fa.accept_13_2_8_10_1_1902 41 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 138 257 (accept_3_2 40 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 138 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 138 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 38 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 138 257 (accept_3_2 37 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 138 257 (Polychromatic418967fa.accept_21_15_12_5_1_9766 36 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 138 257 (accept_3_2 34 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 138 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 33 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 138 257
  (Polychromatic418967fa.accept_19_13_5_10_1_4609 32 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 138 257 (accept_3_2 31 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 138 257 (Polychromatic418967fa.accept_13_4_8_10_1_671 30 138 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 138 257 (Polychromatic418967fa.accept_9_2_3_5_1_60 29 138 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 138 257 (accept_3_2 28 138 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 27
  138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 138 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 26 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 138 257 (accept_3_2 25 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 138 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 24 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 23 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 138 257 (accept_3_2 22 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 138 257 (Polychromatic418967fa.accept_14_7_12_5_1_1861 21 138 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 138 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 20 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 138 257 (accept_3_2 19 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 138 257 (Polychromatic418967fa.accept_13_5_8_10_1_4363 18 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 138 257 (Polychromatic418967fa.accept_9_8_3_5_1_241 17 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 138 257 (accept_3_2 16 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 138 257
  (Polychromatic418967fa.accept_15_14_3_2_1_2811 14 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 138 257 (accept_3_2 13 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 138 257 (Polychromatic418967fa.accept_13_12_8_10_1_1879 12 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 138 257 (accept_3_2 10 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 138 257 (Polychromatic418967fa.accept_10_9_8_7_1_714 9 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 138 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 8 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 138 257 (accept_3_2 7 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  138 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 6 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 138 257 (Polychromatic418967fa.accept_10_5_8_7_1_2174 5 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 138 257 (accept_3_2 4 138 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 138 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 138 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 138 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 2 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 138 257 (accept_3_2 1 138 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 138
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 121 137 257 (Eq.refl Bool.true) (allA_succ_of_accept 120 137 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 120 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 119 137 257 (Polychromatic418967fa.accept_21_14_11_5_1_6591 119 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 137 257 (accept_3_2 118 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 117 137 257 (Polychromatic418967fa.accept_16_5_9_1_1_2070 117 137 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 137 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 116 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 137 257 (accept_3_2 115 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 137 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 114 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 137 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 113 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 137 257 (accept_3_2 112 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 137 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 111 137
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 137 257
  (Polychromatic418967fa.accept_19_15_4_10_1_11697 110 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 137 257 (accept_3_2 109 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 108 137 257 (Polychromatic418967fa.accept_13_4_7_10_1_1200 108 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 137 257 (Polychromatic418967fa.accept_7_2_4_5_1_313
  107 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 137 257 (accept_3_2
  106 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 137 257
  (Polychromatic418967fa.accept_9_6_2_5_1_506 105 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 137 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 104 137 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 137 257 (accept_3_2 103 137 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 137 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 102 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 137 257
  (Polychromatic418967fa.accept_16_5_9_1_1_2070 101 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 137 257 (accept_3_2 100 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 137 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 99 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 137 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 98 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 137 257 (accept_3_2 97 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 137 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 96 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 137 257
  (Polychromatic418967fa.accept_13_4_7_10_1_1200 95 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 137 257 (accept_3_2 94 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 137 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 93 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 137 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 92 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 137 257 (accept_3_2 91 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 137 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 90 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 137 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 89 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 137 257 (accept_3_2 88 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 137 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 87 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 137 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 86 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 137 257 (accept_3_2 85 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 137 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 84 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 137 257
  (Polychromatic418967fa.accept_7_6_4_5_1_314 83 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 137 257 (accept_3_2 82 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 137 257 (Polychromatic418967fa.accept_13_3_7_10_1_668 81 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 137 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 80 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 137 257 (accept_3_2 79 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 137 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 78 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 137 257
  (Polychromatic418967fa.accept_13_12_7_10_1_2662 77 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 137 257 (accept_3_2 76 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 137 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 75 137 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 137 257 (Polychromatic418967fa.accept_16_10_9_1_1_9973 74 137
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 137 257 (accept_3_2 73 137
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 137 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 72 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 137 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 71 137 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 137 257 (accept_3_2 70 137 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 137 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 69 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 137 257 (Polychromatic418967fa.accept_13_3_7_10_1_668
  68 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 137 257 (accept_3_2 67
  137 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 137 257
  (Polychromatic418967fa.accept_9_3_2_5_1_234 66 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 137 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 65 137 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 137 257 (accept_3_2 64 137 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 137 257 (Polychromatic418967fa.accept_19_6_4_10_1_3342 63 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 137 257
  (Polychromatic418967fa.accept_7_6_4_5_1_314 62 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 137 257 (accept_3_2 61 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 137 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 60 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 137 257 (Polychromatic418967fa.accept_21_17_11_5_1_5060 59 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 137 257 (accept_3_2 58 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 137 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 57 137 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 137 257
  (Polychromatic418967fa.accept_13_4_7_10_1_1200 56 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 137 257 (accept_3_2 55 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 137 257 (Polychromatic418967fa.accept_11_10_5_4_1_711 54 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 137 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 53 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 137 257 (accept_3_2 52 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 137 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 51 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 137 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 50 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 137 257 (accept_3_2 49 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 137 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 48 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 137 257 (Polychromatic418967fa.accept_13_8_7_10_1_4362 47 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 137 257 (accept_3_2 46 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 137 257 (Polychromatic418967fa.accept_16_13_9_1_1_3022 45 137
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 137 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 44 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 137 257 (accept_3_2 43 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 137 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 42 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 137 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 41 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 137 257 (accept_3_2 40 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 137 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 39 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 137 257
  (Polychromatic418967fa.accept_13_12_7_10_1_2662 38 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 137 257 (accept_3_2 37 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 137 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 36 137 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 137 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 35 137 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 137 257 (accept_3_2 34 137 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 137 257 (Polychromatic418967fa.accept_9_6_2_5_1_506
  33 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 137 257
  (Polychromatic418967fa.accept_11_10_5_4_1_711 32 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 137 257 (accept_3_2 31 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 137 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 30 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 137 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 29 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 137 257 (accept_3_2 28 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 137 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 27 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 137 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 26 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 137 257 (accept_3_2 25 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 137 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 24 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 137 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 23 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 137 257 (accept_3_2 22 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 137 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 21 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 137 257
  (Polychromatic418967fa.accept_7_6_4_5_1_314 20 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 137 257 (accept_3_2 19 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 137 257 (Polychromatic418967fa.accept_16_2_9_1_1_6404 18 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 137 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 17 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 137 257 (accept_3_2 16 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 137 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 15 137 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 137 257
  (Polychromatic418967fa.accept_18_14_11_5_1_7967 14 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 137 257 (accept_3_2 13 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 137 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 12 137 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 137 257 (Polychromatic418967fa.accept_22_11_5_15_1_7826 11 137
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 137 257 (accept_3_2 10 137
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 137 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 9 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 137 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 8 137 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 137 257 (accept_3_2 7 137 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 137 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 6 137 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 137 257 (Polychromatic418967fa.accept_16_5_9_1_1_2070
  5 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 137 257 (accept_3_2 4
  137 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 137 257
  (Polychromatic418967fa.accept_9_3_2_5_1_234 3 137 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 137 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 2 137 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 137 257 (accept_3_2 1 137 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 137
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 122 136 257 (Eq.refl Bool.true) (allA_of_3_0 122 136 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 123 135 257 (Eq.refl Bool.true) (allA_succ_of_accept 122 135 257 (Polychromatic418967fa.accept_4_2_3_1_1_2
  122 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 135 257 (accept_3_2
  121 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 135 257
  (Polychromatic418967fa.accept_16_8_7_1_1_8875 120 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 119 135 257 (Polychromatic418967fa.accept_13_2_5_10_1_250 119 135 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 135 257 (accept_3_2 118 135 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 117 135 257 (Polychromatic418967fa.accept_11_7_3_4_1_729 117 135 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 135 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 116 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 135 257 (accept_3_2 115 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 135 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 114 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 135 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 113 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 135 257 (accept_3_2 112 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 135 257 (Polychromatic418967fa.accept_22_1_3_15_1_11046 111
  135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 135 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 110 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 135 257 (accept_3_2 109 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 135 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 108 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 135 257 (Polychromatic418967fa.accept_17_5_16_2_1_7094 107 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 135 257 (accept_3_2 106 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 135 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 105 135
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 135 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 104 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 135 257 (accept_3_2 103 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 135 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 135 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 101 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 135 257 (accept_3_2 100 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 135 257 (Polychromatic418967fa.accept_13_8_5_10_1_2701 99 135
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 135 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 98 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 135 257 (accept_3_2 97 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 135 257 (Polychromatic418967fa.accept_21_12_9_5_1_6547 96 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 135 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 95 135 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 135 257 (accept_3_2 94 135 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 135 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 93 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 135 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 92 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 135 257 (accept_3_2 91 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 135 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 135 257 (Polychromatic418967fa.accept_19_13_2_10_1_7416 89 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 135 257 (accept_3_2 88 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 135 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 87 135 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 135 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 86 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 135 257 (accept_3_2 85 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 135 257 (Polychromatic418967fa.accept_11_7_3_4_1_729 84 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 135 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 83 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 135 257 (accept_3_2 82 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 135 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 81 135 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 135 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 80 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 135 257 (accept_3_2 79 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 135 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 135 257 (Polychromatic418967fa.accept_14_7_9_5_1_529 77 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 135 257 (accept_3_2 76 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 135 257 (Polychromatic418967fa.accept_19_18_2_10_1_10412 75
  135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 135 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 135 257 (accept_3_2 73 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 135 257 (Polychromatic418967fa.accept_10_2_5_7_1_1124 72 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 135 257 (Polychromatic418967fa.accept_13_6_5_10_1_1213 71 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 135 257 (accept_3_2 70 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 135 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 69 135
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 135 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 68 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 135 257 (accept_3_2 67 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 135 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 135 257 (Polychromatic418967fa.accept_17_14_16_2_1_4553 65 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 135 257 (accept_3_2 64 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 135 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 63 135
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 135 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 135 257 (accept_3_2 61 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 135 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 60 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 135 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 59 135 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 135 257 (accept_3_2 58 135 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 135 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 57 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 135 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 56 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 135 257 (accept_3_2 55 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 135 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 135 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 53 135 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 135 257 (accept_3_2 52 135 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 135 257 (Polychromatic418967fa.accept_11_7_3_4_1_729 51 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 135 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 135 257 (accept_3_2 49 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 135 257 (Polychromatic418967fa.accept_10_8_5_7_1_358 48 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 135 257 (Polychromatic418967fa.accept_13_8_5_10_1_2701 47 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 135 257 (accept_3_2 46 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 135 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 45 135 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 135 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 44 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 135 257 (accept_3_2 43 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 135 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 135 257 (Polychromatic418967fa.accept_13_2_5_10_1_250 41 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 135 257 (accept_3_2 40 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 135 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 39 135 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 135 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 135 257 (accept_3_2 37 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 135 257 (Polychromatic418967fa.accept_19_17_2_10_1_8940 36 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 135 257 (Polychromatic418967fa.accept_14_7_9_5_1_529 35 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 135 257 (accept_3_2 34 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 135 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 33 135
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 135 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 32 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 135 257 (accept_3_2 31 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 135 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 135 257 (Polychromatic418967fa.accept_11_7_3_4_1_729 29 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 135 257 (accept_3_2 28 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 135 257 (Polychromatic418967fa.accept_19_8_2_10_1_7415 27 135
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 135 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 135 257 (accept_3_2 25 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 135 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 24 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 135 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 23 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 135 257 (accept_3_2 22 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 135 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 21 135
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 135 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 20 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 135 257 (accept_3_2 19 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 135 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 135 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 17 135 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 135 257 (accept_3_2 16 135 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 135 257 (Polychromatic418967fa.accept_13_2_5_10_1_250 15 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 135 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 135 257 (accept_3_2 13 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 135 257 (Polychromatic418967fa.accept_10_2_5_7_1_1124 12 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 135 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 11 135 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 135 257 (accept_3_2 10 135 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 135 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 9 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 135 257
  (Polychromatic418967fa.accept_6_2_3_5_1_26 8 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 135 257 (accept_3_2 7 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  135 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 135 257 (Polychromatic418967fa.accept_17_5_16_2_1_7094 5 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 135 257 (accept_3_2 4 135 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 135 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 3 135 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 135 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 135 257 (accept_3_2 1 135 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 135
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 124 134 257 (Eq.refl Bool.true) (allA_succ_of_accept 123 134 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 123 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 122 134 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 122 134 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 134 257 (accept_3_2 121 134 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 120 134 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 120 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 134 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 119 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 134 257 (accept_3_2 118 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 134 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 117 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 134 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 116 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 134 257 (accept_3_2 115 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 134 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 114 134
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 134 257
  (Polychromatic418967fa.accept_10_3_4_7_1_353 113 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 134 257 (accept_3_2 112 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 111 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 134 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 110 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 134 257 (accept_3_2 109 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 134 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 108 134
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 134 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 107 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 134 257 (accept_3_2 106 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 134 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 105 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 134 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 104 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 134 257 (accept_3_2 103 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 134 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 102 134
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 134 257
  (Polychromatic418967fa.accept_7_3_1_5_1_44 101 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 134 257 (accept_3_2 100 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 134 257 (Polychromatic418967fa.accept_13_7_4_10_1_2675 98 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 134 257 (accept_3_2 97 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 134 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 96 134 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 134 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 95 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 134 257 (accept_3_2 94 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 134 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 134 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 92 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 134 257 (accept_3_2 91 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 134 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 90 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 134 257
  (Polychromatic418967fa.accept_13_11_4_10_1_3440 89 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 134 257 (accept_3_2 88 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 87 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 134 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 134 257 (Polychromatic418967fa.accept_11_9_2_4_1_707 86 134
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 134 257 (accept_3_2 85 134
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 134 257
  (Polychromatic418967fa.accept_9_3_8_5_1_65 84 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 83 134 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 134 257 (accept_3_2 82 134 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 134 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 134 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 80
  134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 134 257 (accept_3_2 79
  134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 134 257
  (Polychromatic418967fa.accept_9_6_8_5_1_837 78 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 134 257 (Polychromatic418967fa.accept_21_14_8_5_1_6586 77 134 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 134 257 (accept_3_2 76 134 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 134 257 (Polychromatic418967fa.accept_7_4_1_5_1_540
  74 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 134 257 (accept_3_2 73
  134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 134 257
  (Polychromatic418967fa.accept_10_2_4_7_1_352 72 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 134 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 134 257 (accept_3_2 70 134 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 134 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 134 257 (Polychromatic418967fa.accept_12_8_2_5_1_844
  68 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 134 257 (accept_3_2 67
  134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 134 257
  (Polychromatic418967fa.accept_7_3_1_5_1_44 66 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 134 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 65 134 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 134 257 (accept_3_2 64 134 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 134 257 (Polychromatic418967fa.accept_7_6_1_5_1_322
  62 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 134 257 (accept_3_2 61
  134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 134 257
  (Polychromatic418967fa.accept_7_4_1_5_1_540 60 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 134 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 134 257 (accept_3_2 58 134 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 134 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 134 257 (Polychromatic418967fa.accept_9_2_8_5_1_228
  56 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 134 257 (accept_3_2 55
  134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 134 257
  (Polychromatic418967fa.accept_19_16_1_10_1_15686 54 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 134 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 53 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 134 257 (accept_3_2 52 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 134 257
  (Polychromatic418967fa.accept_11_6_2_4_1_1703 50 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 134 257 (accept_3_2 49 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 134 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 48 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 134 257 (accept_3_2 46 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 134 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 134 257
  (Polychromatic418967fa.accept_12_8_2_5_1_844 44 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 134 257 (accept_3_2 43 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 134 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 42 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 134 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 41 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 134 257 (accept_3_2 40 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 134 257
  (Polychromatic418967fa.accept_7_3_1_5_1_44 38 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 134 257 (accept_3_2 37 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 134 257 (Polychromatic418967fa.accept_19_17_1_10_1_4671 36 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 134 257 (accept_3_2 34 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 134 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 134 257
  (Polychromatic418967fa.accept_7_4_1_5_1_540 32 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 134 257 (accept_3_2 31 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 134 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 30 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 134 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 29 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 134 257 (accept_3_2 28 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 134 257
  (Polychromatic418967fa.accept_19_7_1_10_1_4702 26 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 134 257 (accept_3_2 25 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 134 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 24 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 23 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 134 257 (accept_3_2 22 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 134 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 134 257
  (Polychromatic418967fa.accept_7_6_1_5_1_322 20 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 134 257 (accept_3_2 19 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 134 257 (Polychromatic418967fa.accept_7_4_1_5_1_540 18 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 134 257 (Polychromatic418967fa.accept_7_3_1_5_1_44 17 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 134 257 (accept_3_2 16 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 134 257
  (Polychromatic418967fa.accept_13_1_4_10_1_622 14 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 134 257 (accept_3_2 13 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 134 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 12 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 134 257 (accept_3_2 10 134 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 134 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 134 257
  (Polychromatic418967fa.accept_12_8_2_5_1_844 8 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 134 257 (accept_3_2 7 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  134 257 (Polychromatic418967fa.accept_7_6_1_5_1_322 6 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 134 257 (Polychromatic418967fa.accept_13_5_4_10_1_1244 5 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 134 257 (accept_3_2 4 134 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 134 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 134 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 134 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 2 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 134 257 (accept_3_2 1 134 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 134
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 125 133 257 (Eq.refl Bool.true) (allA_of_3_0 125 133 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 126 132 257 (Eq.refl Bool.true) (allA_succ_of_accept 125 132 257
  (Polychromatic418967fa.accept_8_5_4_1_1_111 125 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 132 257 (accept_3_2 124 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 132 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 123 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 132 257 (Polychromatic418967fa.accept_13_5_2_10_1_248 122 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 132 257 (accept_3_2 121 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 132 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 120 132
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 132 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 119 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 132 257 (accept_3_2 118 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 132 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 117 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 132 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 116 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 132 257 (accept_3_2 115 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 132 257 (Polychromatic418967fa.accept_10_4_2_7_1_373 114 132
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 132 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 113 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 132 257 (accept_3_2 112 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 132 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 111 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 132 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 110 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 132 257 (accept_3_2 109 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 132 257 (Polychromatic418967fa.accept_15_3_12_2_1_507 108 132
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 132 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 107 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 132 257 (accept_3_2 106 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 132 257 (Polychromatic418967fa.accept_10_5_2_7_1_345 105 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 132 257 (Polychromatic418967fa.accept_10_4_2_7_1_373 104 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 132 257 (accept_3_2 103 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 132 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 102 132
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 132 257
  (Polychromatic418967fa.accept_8_5_4_1_1_111 101 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 132 257 (accept_3_2 100 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 132 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 99 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 132 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 98 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 132 257 (accept_3_2 97 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 132 257 (Polychromatic418967fa.accept_13_5_2_10_1_248 96 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 132 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 95 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 132 257 (accept_3_2 94 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 132 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 93 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 132 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 92 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 132 257 (accept_3_2 91 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 132 257 (Polychromatic418967fa.accept_13_12_2_10_1_2698 90 132 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 132 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 89 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 132 257 (accept_3_2 88 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 132 257 (Polychromatic418967fa.accept_18_15_6_5_1_3972 87 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 132 257 (Polychromatic418967fa.accept_13_8_2_10_1_652 86 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 132 257 (accept_3_2 85 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 132 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 84 132 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 132 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 83 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 132 257 (accept_3_2 82 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 132 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 81 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 132 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 80 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 132 257 (accept_3_2 79 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 132 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 78 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 132 257
  (Polychromatic418967fa.accept_8_5_4_1_1_111 77 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 132 257 (accept_3_2 76 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 132 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 75 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 132 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 74 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 132 257 (accept_3_2 73 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 132 257 (Polychromatic418967fa.accept_16_8_4_1_1_2102 72 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 132 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 71 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 132 257 (accept_3_2 70 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 132 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 69 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 132 257 (Polychromatic418967fa.accept_13_3_2_10_1_2697 68 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 132 257 (accept_3_2 67 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 132 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 66 132 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 132 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 65 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 132 257 (accept_3_2 64 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 132 257 (Polychromatic418967fa.accept_13_11_2_10_1_4399 63 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 132 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 62 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 132 257 (accept_3_2 61 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 132 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 60 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 132 257
  (Polychromatic418967fa.accept_10_9_2_7_1_1096 59 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 132 257 (accept_3_2 58 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 132 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 57 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 132 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 56 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 132 257 (accept_3_2 55 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 132 257 (Polychromatic418967fa.accept_10_4_2_7_1_373 54 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 132 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 53 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 132 257 (accept_3_2 52 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 132 257 (Polychromatic418967fa.accept_13_12_2_10_1_2698 51 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 132 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 50 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 132 257 (accept_3_2 49 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 132 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 48 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 132 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 47 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 132 257 (accept_3_2 46 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 132 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 45 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 132 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 44 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 132 257 (accept_3_2 43 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 132 257 (Polychromatic418967fa.accept_13_3_2_10_1_2697 42 132 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 132 257
  (Polychromatic418967fa.accept_14_13_6_5_1_1853 41 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 132 257 (accept_3_2 40 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 132 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 39 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 132 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 38 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 132 257 (accept_3_2 37 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 132 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 36 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 132 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 35 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 132 257 (accept_3_2 34 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 132 257 (Polychromatic418967fa.accept_15_3_12_2_1_507 33 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 132 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 32 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 132 257 (accept_3_2 31 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 132 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 30 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 132 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 29 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 132 257 (accept_3_2 28 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 132 257 (Polychromatic418967fa.accept_14_13_6_5_1_1853 27 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 132 257 (Polychromatic418967fa.accept_9_8_6_5_1_513 26 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 132 257 (accept_3_2 25 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 132 257 (Polychromatic418967fa.accept_10_4_2_7_1_373 24 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 132 257
  (Polychromatic418967fa.accept_17_6_13_2_1_4549 23 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 132 257 (accept_3_2 22 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 132 257 (Polychromatic418967fa.accept_8_5_4_1_1_111 21 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 132 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 20 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 132 257 (accept_3_2 19 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 132 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 18 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 132 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 17 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 132 257 (accept_3_2 16 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 132 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 15 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 132 257 (Polychromatic418967fa.accept_10_4_2_7_1_373 14 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 132 257 (accept_3_2 13 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 132 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 12 132 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 132 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 11 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 132 257 (accept_3_2 10 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  132 257 (Polychromatic418967fa.accept_10_9_2_7_1_1096 9 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 132 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 8 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 132 257 (accept_3_2 7 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 132 257 (Polychromatic418967fa.accept_13_6_2_10_1_1240 6 132 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 132 257
  (Polychromatic418967fa.accept_8_5_4_1_1_111 5 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 132 257 (accept_3_2 4 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  132 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 3 132 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 132 257 (Polychromatic418967fa.accept_9_2_6_5_1_227 2 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 132 257 (accept_3_2 1 132 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 132
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 127 131 257 (Eq.refl Bool.true) (allA_succ_of_accept 126 131 257 (Polychromatic418967fa.accept_4_2_3_1_1_2
  126 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 131 257
  (Polychromatic418967fa.accept_15_5_11_2_1_1095 125 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 124 131 257 (accept_3_2 124 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 123 131 257 (Polychromatic418967fa.accept_17_4_12_2_1_2349 123 131 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 131 257 (Polychromatic418967fa.accept_4_2_3_1_1_2
  122 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 131 257 (accept_3_2
  121 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 131 257
  (Polychromatic418967fa.accept_28_8_19_5_1_15685 120 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 119 131 257 (Polychromatic418967fa.accept_24_23_11_17_1_8885 119 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 131 257 (accept_3_2 118 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 131 257 (Polychromatic418967fa.accept_23_2_16_4_1_12491 117
  131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 131 257
  (Polychromatic418967fa.accept_10_6_1_7_1_342 116 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 131 257 (accept_3_2 115 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 131 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 114 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 131 257 (Polychromatic418967fa.accept_13_9_1_10_1_647 113 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 131 257 (accept_3_2 112 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 131 257 (Polychromatic418967fa.accept_15_6_11_2_1_2801 111
  131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 131 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 110 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 131 257 (accept_3_2 109 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 131 257 (Polychromatic418967fa.accept_13_4_1_10_1_693 108 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 131 257 (Polychromatic418967fa.accept_19_12_17_10_1_7365 107 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 131 257 (accept_3_2 106 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 131 257 (Polychromatic418967fa.accept_20_5_11_17_1_5466 105
  131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 131 257
  (Polychromatic418967fa.accept_10_4_1_7_1_371 104 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 131 257 (accept_3_2 103 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 131 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 131 257 (Polychromatic418967fa.accept_20_1_11_17_1_1639 101 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 131 257 (accept_3_2 100 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 131 257 (Polychromatic418967fa.accept_15_9_11_2_1_1882 99 131
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 131 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 98 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 131 257 (accept_3_2 97 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 131 257 (Polychromatic418967fa.accept_10_6_1_7_1_342 96 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 131 257 (Polychromatic418967fa.accept_13_4_1_10_1_693 95 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 131 257 (accept_3_2 94 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 131 257 (Polychromatic418967fa.accept_11_5_10_4_1_1157 93 131
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 131 257
  (Polychromatic418967fa.accept_17_7_12_2_1_7105 92 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 131 257 (accept_3_2 91 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 131 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 131 257 (Polychromatic418967fa.accept_13_11_1_10_1_648 89 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 131 257 (accept_3_2 88 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 131 257 (Polychromatic418967fa.accept_13_9_1_10_1_647 87 131
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 131 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 86 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 131 257 (accept_3_2 85 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 131 257 (Polychromatic418967fa.accept_10_4_1_7_1_371 84 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 131 257 (Polychromatic418967fa.accept_19_7_17_10_1_4630 83 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 131 257 (accept_3_2 82 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 131 257 (Polychromatic418967fa.accept_15_6_11_2_1_2801 81 131
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 131 257
  (Polychromatic418967fa.accept_15_5_11_2_1_1095 80 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 131 257 (accept_3_2 79 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 131 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 131 257 (Polychromatic418967fa.accept_16_13_3_1_1_2100 77 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 131 257 (accept_3_2 76 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 131 257 (Polychromatic418967fa.accept_17_7_12_2_1_7105 75 131
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 131 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 131 257 (accept_3_2 73 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 131 257 (Polychromatic418967fa.accept_17_4_12_2_1_2349 72 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 131 257 (Polychromatic418967fa.accept_11_5_10_4_1_1157 71 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 131 257 (accept_3_2 70 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 131 257 (Polychromatic418967fa.accept_13_4_1_10_1_693 69 131
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 131 257
  (Polychromatic418967fa.accept_16_4_3_1_1_8843 68 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 131 257 (accept_3_2 67 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 131 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 131 257 (Polychromatic418967fa.accept_15_5_11_2_1_1095 65 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 131 257 (accept_3_2 64 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 131 257 (Polychromatic418967fa.accept_13_11_1_10_1_648 63 131
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 131 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 131 257 (accept_3_2 61 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 131 257 (Polychromatic418967fa.accept_11_5_10_4_1_1157 60 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 131 257 (Polychromatic418967fa.accept_19_2_17_10_1_4629 59 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 131 257 (accept_3_2 58 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 131 257 (Polychromatic418967fa.accept_17_6_12_2_1_10966 57 131
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 131 257
  (Polychromatic418967fa.accept_10_6_1_7_1_342 56 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 131 257 (accept_3_2 55 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 131 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 131 257 (Polychromatic418967fa.accept_19_15_17_10_1_8935 53 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 131 257 (accept_3_2 52 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 131 257 (Polychromatic418967fa.accept_15_6_11_2_1_2801 51 131
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 131 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 131 257 (accept_3_2 49 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 131 257 (Polychromatic418967fa.accept_13_9_1_10_1_647 48 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 131 257 (Polychromatic418967fa.accept_24_23_11_17_1_8885 47 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 131 257 (accept_3_2 46 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 131 257 (Polychromatic418967fa.accept_16_13_3_1_1_2100 45 131
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 131 257
  (Polychromatic418967fa.accept_10_4_1_7_1_371 44 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 131 257 (accept_3_2 43 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 131 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 131 257 (Polychromatic418967fa.accept_17_7_12_2_1_7105 41 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 131 257 (accept_3_2 40 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 131 257 (Polychromatic418967fa.accept_15_9_11_2_1_1882 39 131
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 131 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 131 257 (accept_3_2 37 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 131 257 (Polychromatic418967fa.accept_10_6_1_7_1_342 36 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 131 257 (Polychromatic418967fa.accept_13_9_1_10_1_647 35 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 131 257 (accept_3_2 34 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 131 257 (Polychromatic418967fa.accept_22_11_21_15_1_7853 33
  131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 131 257
  (Polychromatic418967fa.accept_23_9_16_4_1_9128 32 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 131 257 (accept_3_2 31 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 131 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 131 257 (Polychromatic418967fa.accept_16_13_3_1_1_2100 29 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 131 257 (accept_3_2 28 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 131 257 (Polychromatic418967fa.accept_11_5_10_4_1_1157 27 131
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 131 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 131 257 (accept_3_2 25 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 131 257 (Polychromatic418967fa.accept_10_4_1_7_1_371 24 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 131 257 (Polychromatic418967fa.accept_17_6_12_2_1_10966 23 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 131 257 (accept_3_2 22 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 131 257 (Polychromatic418967fa.accept_15_6_11_2_1_2801 21 131
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 131 257
  (Polychromatic418967fa.accept_15_5_11_2_1_1095 20 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 131 257 (accept_3_2 19 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 131 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 131 257 (Polychromatic418967fa.accept_13_4_1_10_1_693 17 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 131 257 (accept_3_2 16 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 131 257 (Polychromatic418967fa.accept_19_15_17_10_1_8935 15
  131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 131 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 131 257 (accept_3_2 13 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 131 257 (Polychromatic418967fa.accept_19_12_17_10_1_7365 12 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 11 131 257 (Polychromatic418967fa.accept_13_11_1_10_1_648 11 131 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 131 257 (accept_3_2 10 131 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 131 257 (Polychromatic418967fa.accept_13_9_1_10_1_647
  9 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 131 257
  (Polychromatic418967fa.accept_19_8_17_10_1_8900 8 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 131 257 (accept_3_2 7 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  131 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 131 257 (Polychromatic418967fa.accept_11_5_10_4_1_1157 5 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 131 257 (accept_3_2 4 131 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 131 257 (Polychromatic418967fa.accept_24_3_11_17_1_10650 3 131
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 131 257
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 131 257 (accept_3_2 1 131 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 131
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 128 130 257 (Eq.refl Bool.true) (allA_of_3_0 128 130 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ 129 257 (allA_succ_of_accept 128 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 128 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 129 257 (accept_3_2 127 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 126 129 257 (Polychromatic418967fa.accept_13_9_12_10_1_242 126
  129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 129 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 125 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 129 257 (accept_3_2 124 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 129 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 123 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 122 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 129 257 (accept_3_2 121 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 129 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 120 129
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 129 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 119 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 129 257 (accept_3_2 118 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 129 257 (Polychromatic418967fa.accept_11_7_8_4_1_718 117 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 116 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 129 257 (accept_3_2 115 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 129 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 114 129
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 129 257
  (Polychromatic418967fa.accept_7_1_3_5_1_33 113 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 129 257 (accept_3_2 112 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 129 257 (Polychromatic418967fa.accept_11_1_8_4_1_717 111 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 110 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 129 257 (accept_3_2 109 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 129 257 (Polychromatic418967fa.accept_10_8_9_7_1_1118 108 129
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 129 257
  (Polychromatic418967fa.accept_7_2_3_5_1_34 107 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 129 257 (accept_3_2 106 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 129 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 105 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 104 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 129 257 (accept_3_2 103 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 129 257 (Polychromatic418967fa.accept_10_2_9_7_1_720 102 129
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 129 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 101 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 129 257 (accept_3_2 100 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 129 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 99 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 98 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 129 257 (accept_3_2 97 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 129 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 96 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 129 257
  (Polychromatic418967fa.accept_11_7_8_4_1_718 95 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 129 257 (accept_3_2 94 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 129 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 93 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 92 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 129 257 (accept_3_2 91 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 129 257 (Polychromatic418967fa.accept_19_14_15_10_1_3359 90 129 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 129 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 89 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 129 257 (accept_3_2 88 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 129 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 87 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 86 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 129 257 (accept_3_2 85 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 129 257 (Polychromatic418967fa.accept_11_7_8_4_1_718 84 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 129 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 83 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 129 257 (accept_3_2 82 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 129 257 (Polychromatic418967fa.accept_19_5_15_10_1_7405 81 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 80 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 129 257 (accept_3_2 79 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 129 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 78 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 129 257
  (Polychromatic418967fa.accept_24_5_9_17_1_8872 77 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 129 257 (accept_3_2 76 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 129 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 75 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 74 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 129 257 (accept_3_2 73 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 129 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 72 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 129 257
  (Polychromatic418967fa.accept_7_1_3_5_1_33 71 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 129 257 (accept_3_2 70 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 129 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 69 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 68 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 129 257 (accept_3_2 67 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 129 257 (Polychromatic418967fa.accept_17_15_10_2_1_2309 66 129 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 129 257
  (Polychromatic418967fa.accept_7_2_3_5_1_34 65 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 129 257 (accept_3_2 64 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 129 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 63 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 62 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 129 257 (accept_3_2 61 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 129 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 60 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 129 257
  (Polychromatic418967fa.accept_13_7_12_10_1_640 59 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 129 257 (accept_3_2 58 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 129 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 57 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 56 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 129 257 (accept_3_2 55 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 129 257 (Polychromatic418967fa.accept_13_2_12_10_1_2649 54 129 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 129 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 53 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 129 257 (accept_3_2 52 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 129 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 51 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 50 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 129 257 (accept_3_2 49 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 129 257 (Polychromatic418967fa.accept_10_8_9_7_1_1118 48 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 129 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 47 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 129 257 (accept_3_2 46 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 129 257 (Polychromatic418967fa.accept_11_1_8_4_1_717 45 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 44 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 129 257 (accept_3_2 43 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 129 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 42 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 129 257
  (Polychromatic418967fa.accept_13_2_12_10_1_2649 41 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 129 257 (accept_3_2 40 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 129 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 39 129 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 38 129 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 129 257 (accept_3_2 37 129 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 129 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 36
  129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 129 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 35 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 129 257 (accept_3_2 34 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 129 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 33 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 32 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 129 257 (accept_3_2 31 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 129 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 30 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 129 257
  (Polychromatic418967fa.accept_7_1_3_5_1_33 29 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 129 257 (accept_3_2 28 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 129 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 27 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 26 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 129 257 (accept_3_2 25 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 129 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 24 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 129 257
  (Polychromatic418967fa.accept_7_2_3_5_1_34 23 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 129 257 (accept_3_2 22 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 129 257 (Polychromatic418967fa.accept_13_8_12_10_1_4414 21 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 20 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 129 257 (accept_3_2 19 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 129 257 (Polychromatic418967fa.accept_10_8_9_7_1_1118 18 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 129 257
  (Polychromatic418967fa.accept_9_8_3_5_1_241 17 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 129 257 (accept_3_2 16 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 129 257 (Polychromatic418967fa.accept_7_1_3_5_1_33 15 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 14 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 129 257 (accept_3_2 13 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 129 257 (Polychromatic418967fa.accept_10_2_9_7_1_720 12 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 129 257
  (Polychromatic418967fa.accept_9_2_3_5_1_60 11 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 129 257 (accept_3_2 10 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  129 257 (Polychromatic418967fa.accept_7_2_3_5_1_34 9 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 8 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 129 257 (accept_3_2 7 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 129 257 (Polychromatic418967fa.accept_9_6_3_5_1_240 6 129 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 129 257
  (Polychromatic418967fa.accept_19_5_15_10_1_7405 5 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 129 257 (accept_3_2 4 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  129 257 (Polychromatic418967fa.accept_12_3_9_5_1_853 3 129 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 129 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 2 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 129 257 (accept_3_2 1 129 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 129
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 128 257 (allA_succ_of_accept 127 128 257 (accept_3_2 127 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 126 128 257 (Polychromatic418967fa.accept_15_6_8_2_1_104 126 128 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 128 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 125 128
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 128 257 (accept_3_2 124 128
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 123 128 257
  (Polychromatic418967fa.accept_6_3_2_5_1_32 123 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 122 128 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 122 128 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 128 257 (accept_3_2 121 128 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 120 128 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 120 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 128 257
  (Polychromatic418967fa.accept_10_9_8_7_1_714 119 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 128 257 (accept_3_2 118 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 117 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 128 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 116 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 128 257 (accept_3_2 115 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 128 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 114 128
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 128 257
  (Polychromatic418967fa.accept_11_3_7_4_1_1133 113 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 128 257 (accept_3_2 112 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 111 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 128 257 (Polychromatic418967fa.accept_12_2_8_5_1_408 110 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 128 257 (accept_3_2 109 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 128 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 108 128
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 128 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 107 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 128 257 (accept_3_2 106 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 105 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 128 257 (Polychromatic418967fa.accept_21_20_2_5_1_15684 104 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 128 257 (accept_3_2 103 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 128 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 102 128
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 128 257
  (Polychromatic418967fa.accept_7_3_2_5_1_147 101 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 128 257 (accept_3_2 100 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 99 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 128 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 98 128 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 128 257 (accept_3_2 97 128 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 128 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 96 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 128 257
  (Polychromatic418967fa.accept_7_4_2_5_1_527 95 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 128 257 (accept_3_2 94 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 128 257 (Polychromatic418967fa.accept_13_1_11_10_1_1258 92 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 128 257 (accept_3_2 91 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 128 257 (Polychromatic418967fa.accept_13_12_11_10_1_2711 90
  128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 128 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 89 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 128 257 (accept_3_2 88 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 87 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 128 257 (Polychromatic418967fa.accept_12_2_8_5_1_408 86 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 128 257 (accept_3_2 85 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 128 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 84 128 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 128 257
  (Polychromatic418967fa.accept_19_7_14_10_1_6034 83 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 128 257 (accept_3_2 82 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 81 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 128 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 128 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 80 128 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 128 257 (accept_3_2 79 128 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 128 257 (Polychromatic418967fa.accept_9_6_2_5_1_506
  78 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 128 257
  (Polychromatic418967fa.accept_13_12_11_10_1_2711 77 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 128 257 (accept_3_2 76 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 75 128 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 128 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 74 128 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 128 257 (accept_3_2 73 128 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 128 257 (Polychromatic418967fa.accept_17_4_9_2_1_9721
  72 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 128 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 71 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 128 257 (accept_3_2 70 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 128 257 (Polychromatic418967fa.accept_13_3_11_10_1_2647 68 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 128 257 (accept_3_2 67 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 128 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 66 128 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 128 257
  (Polychromatic418967fa.accept_10_5_8_7_1_2174 65 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 128 257 (accept_3_2 64 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 63 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 128 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 62 128 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 128 257 (accept_3_2 61 128 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 128 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 60 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 128 257
  (Polychromatic418967fa.accept_7_3_2_5_1_147 59 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 128 257 (accept_3_2 58 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 128 257 (Polychromatic418967fa.accept_13_4_11_10_1_1226 56 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 128 257 (accept_3_2 55 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 128 257 (Polychromatic418967fa.accept_13_2_11_10_1_1881 54 128
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 128 257
  (Polychromatic418967fa.accept_7_4_2_5_1_527 53 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 128 257 (accept_3_2 52 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 51 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 128 257 (Polychromatic418967fa.accept_12_2_8_5_1_408 50 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 128 257 (accept_3_2 49 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 128 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 48 128 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 128 257
  (Polychromatic418967fa.accept_11_3_7_4_1_1133 47 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 128 257 (accept_3_2 46 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 128 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 44 128 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 128 257 (accept_3_2 43 128 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 128 257 (Polychromatic418967fa.accept_9_6_2_5_1_506 42 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 128 257
  (Polychromatic418967fa.accept_11_8_7_4_1_3011 41 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 128 257 (accept_3_2 40 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 39 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 128 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 38 128 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 128 257 (accept_3_2 37 128 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 128 257 (Polychromatic418967fa.accept_11_3_7_4_1_1133 36 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 128 257
  (Polychromatic418967fa.accept_9_8_2_5_1_237 35 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 128 257 (accept_3_2 34 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 128 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 32 128 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 128 257 (accept_3_2 31 128 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 128 257 (Polychromatic418967fa.accept_9_3_2_5_1_234 30 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 128 257
  (Polychromatic418967fa.accept_10_9_8_7_1_714 29 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 128 257 (accept_3_2 28 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 27 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 128 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 26 128 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 128 257 (accept_3_2 25 128 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 128 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 24 128 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 128 257
  (Polychromatic418967fa.accept_19_4_14_10_1_7467 23 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 128 257 (accept_3_2 22 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 128 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 128 257 (Polychromatic418967fa.accept_19_1_14_10_1_4619 20 128
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 128 257 (accept_3_2 19 128
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 128 257
  (Polychromatic418967fa.accept_7_4_2_5_1_527 18 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 128 257 (Polychromatic418967fa.accept_7_3_2_5_1_147 17 128 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 128 257 (accept_3_2 16 128 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 15 128 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 128 257 (Polychromatic418967fa.accept_11_3_7_4_1_1133
  14 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 128 257 (accept_3_2 13
  128 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 128 257
  (Polychromatic418967fa.accept_9_3_2_5_1_234 12 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 128 257 (Polychromatic418967fa.accept_7_4_2_5_1_527 11 128 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 128 257 (accept_3_2 10 128 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 128 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 128 257 (Polychromatic418967fa.accept_9_8_2_5_1_237 8
  128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 128 257 (accept_3_2 7 128
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 128 257
  (Polychromatic418967fa.accept_9_6_2_5_1_506 6 128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 128 257 (Polychromatic418967fa.accept_10_5_8_7_1_2174 5 128 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 128 257 (accept_3_2 4 128 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 128 257 (Polychromatic418967fa.accept_6_3_2_5_1_32 3 128 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 128 257 (Polychromatic418967fa.accept_12_2_8_5_1_408 2
  128 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 128 257 (accept_3_2 1 128
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 128
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 127 257 (allA_of_3_0 127 127 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 126 257
  (allA_succ_of_accept 125 126 257 (Polychromatic418967fa.accept_16_13_14_1_1_2094 125 126 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 126 257 (accept_3_2 124 126 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 123 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 123 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 126 257
  (Polychromatic418967fa.accept_19_8_12_10_1_9002 122 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 121 126 257 (accept_3_2 121 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 120 126 257 (Polychromatic418967fa.accept_11_10_5_4_1_711 120 126 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50
  119 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 126 257 (accept_3_2
  118 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 126 257
  (Polychromatic418967fa.accept_15_12_6_2_1_2760 117 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 126 257 (Polychromatic418967fa.accept_13_12_9_10_1_1223 116 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 126 257 (accept_3_2 115 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 126 257 (Polychromatic418967fa.accept_17_12_7_2_1_4561 114
  126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 126 257
  (Polychromatic418967fa.accept_10_3_6_7_1_2188 113 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 126 257 (accept_3_2 112 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 111 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 126 257 (Polychromatic418967fa.accept_13_6_9_10_1_1201 110 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 126 257 (accept_3_2 109 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 126 257 (Polychromatic418967fa.accept_23_16_11_4_1_7328 108
  126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 126 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 107 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 126 257 (accept_3_2 106 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 126 257 (Polychromatic418967fa.accept_13_1_9_10_1_625 105 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 126 257 (Polychromatic418967fa.accept_19_9_12_10_1_10393 104 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 126 257 (accept_3_2 103 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 126 257 (Polychromatic418967fa.accept_15_12_6_2_1_2760 102
  126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 126 257
  (Polychromatic418967fa.accept_10_1_6_7_1_710 101 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 126 257 (accept_3_2 100 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 126 257 (Polychromatic418967fa.accept_11_10_5_4_1_711 98 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 126 257 (accept_3_2 97 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 126 257 (Polychromatic418967fa.accept_20_16_6_17_1_9979 96 126
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 126 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 95 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 126 257 (accept_3_2 94 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 126 257 (Polychromatic418967fa.accept_10_3_6_7_1_2188 93 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 126 257 (Polychromatic418967fa.accept_13_1_9_10_1_625 92 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 126 257 (accept_3_2 91 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 126 257 (Polychromatic418967fa.accept_13_12_9_10_1_1223 90 126
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 126 257
  (Polychromatic418967fa.accept_20_9_6_17_1_1654 89 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 126 257 (accept_3_2 88 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 126 257 (Polychromatic418967fa.accept_15_11_6_2_1_1106 86 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 126 257 (accept_3_2 85 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 126 257 (Polychromatic418967fa.accept_13_6_9_10_1_1201 84 126
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 126 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 83 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 126 257 (accept_3_2 82 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 126 257 (Polychromatic418967fa.accept_10_1_6_7_1_710 81 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 126 257 (Polychromatic418967fa.accept_17_12_7_2_1_4561 80 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 126 257 (accept_3_2 79 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 126 257 (Polychromatic418967fa.accept_19_2_12_10_1_7478 78 126
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 126 257
  (Polychromatic418967fa.accept_13_12_9_10_1_1223 77 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 126 257 (accept_3_2 76 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 126 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 126 257 (Polychromatic418967fa.accept_19_17_12_10_1_7404 74
  126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 126 257 (accept_3_2 73
  126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 126 257
  (Polychromatic418967fa.accept_15_12_6_2_1_2760 72 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 126 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 126 257 (accept_3_2 70 126 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 126 257 (Polychromatic418967fa.accept_20_9_6_17_1_1654 69 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 126 257
  (Polychromatic418967fa.accept_15_8_6_2_1_1128 68 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 126 257 (accept_3_2 67 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 126 257 (Polychromatic418967fa.accept_13_1_9_10_1_625 66 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 126 257 (Polychromatic418967fa.accept_11_10_5_4_1_711 65 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 126 257 (accept_3_2 64 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 126 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 126 257
  (Polychromatic418967fa.accept_23_16_11_4_1_7328 62 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 126 257 (accept_3_2 61 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 126 257 (Polychromatic418967fa.accept_17_9_7_2_1_2347 60 126 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 126 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 126 257 (accept_3_2 58 126 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 126 257
  (Polychromatic418967fa.accept_15_12_6_2_1_2760 57 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 126 257 (Polychromatic418967fa.accept_15_11_6_2_1_1106 56 126 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 126 257 (accept_3_2 55 126 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 126 257 (Polychromatic418967fa.accept_11_10_5_4_1_711 54 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 126 257
  (Polychromatic418967fa.accept_10_3_6_7_1_2188 53 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 126 257 (accept_3_2 52 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 126 257 (Polychromatic418967fa.accept_27_23_18_14_1_15683 50 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 126 257 (accept_3_2 49 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 126 257 (Polychromatic418967fa.accept_22_4_16_15_1_3007 48 126
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 126 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 126 257 (accept_3_2 46 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 126 257 (Polychromatic418967fa.accept_13_6_9_10_1_1201 45 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 126 257 (Polychromatic418967fa.accept_19_6_12_10_1_4683 44 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 126 257 (accept_3_2 43 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 126 257 (Polychromatic418967fa.accept_15_12_6_2_1_2760 42 126
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 126 257
  (Polychromatic418967fa.accept_10_1_6_7_1_710 41 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 126 257 (accept_3_2 40 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 126 257 (Polychromatic418967fa.accept_13_12_9_10_1_1223 38 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 126 257 (accept_3_2 37 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 126 257 (Polychromatic418967fa.accept_16_4_14_1_1_1241 36 126
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 126 257
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 126 257 (accept_3_2 34 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 126 257 (Polychromatic418967fa.accept_10_3_6_7_1_2188 33 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 126 257 (Polychromatic418967fa.accept_11_10_5_4_1_711 32 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 126 257 (accept_3_2 31 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 126 257 (Polychromatic418967fa.accept_17_13_7_2_1_4562 30 126
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 126 257
  (Polychromatic418967fa.accept_16_13_14_1_1_2094 29 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 126 257 (accept_3_2 28 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 126 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 126 257 (Polychromatic418967fa.accept_15_11_6_2_1_1106 26 126
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 126 257 (accept_3_2 25 126
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 126 257
  (Polychromatic418967fa.accept_29_24_10_25_1_15682 24 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 23 126 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 126 257 (accept_3_2 22 126 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 126 257 (Polychromatic418967fa.accept_10_1_6_7_1_710 21 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 126 257
  (Polychromatic418967fa.accept_16_4_14_1_1_1241 20 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 126 257 (accept_3_2 19 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 126 257 (Polychromatic418967fa.accept_23_18_11_4_1_15681 18 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 17 126 257 (Polychromatic418967fa.accept_19_17_12_10_1_7404 17 126 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 126 257 (accept_3_2 16 126 257
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 15
  126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 126 257
  (Polychromatic418967fa.accept_13_1_9_10_1_625 14 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 126 257 (accept_3_2 13 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 126 257 (Polychromatic418967fa.accept_13_12_9_10_1_1223 12 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 126 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 126 257 (accept_3_2 10 126 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 126 257 (Polychromatic418967fa.accept_17_9_7_2_1_2347 9 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 126 257
  (Polychromatic418967fa.accept_15_8_6_2_1_1128 8 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 126 257 (accept_3_2 7 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  126 257 (Polychromatic418967fa.accept_13_6_9_10_1_1201 6 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 126 257 (Polychromatic418967fa.accept_27_5_18_14_1_5921 5 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 126 257 (accept_3_2 4 126 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 126 257 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 126 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 126 257
  (Polychromatic418967fa.accept_19_2_12_10_1_7478 2 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 126 257 (accept_3_2 1 126 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 126
  257))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 125 257 (allA_succ_of_accept 124 125 257 (accept_3_2 124 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 123 125 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 123 125 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 125 257 (Polychromatic418967fa.accept_10_2_5_7_1_1124 122 125
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 125 257 (accept_3_2 121 125
  257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 125 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 120 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 119 125 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 119 125 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 125 257 (accept_3_2 118 125 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 117 125 257 (Polychromatic418967fa.accept_15_12_5_2_1_2786 117 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 125 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 116 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 125 257 (accept_3_2 115 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 125 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 114 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 125 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 113 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 125 257 (accept_3_2 112 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 125 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 111 125
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 125 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 110 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 125 257 (accept_3_2 109 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 125 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 108 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 125 257 (Polychromatic418967fa.accept_19_12_11_10_1_6024 107 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 125 257 (accept_3_2 106 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 125 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 105 125
  257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 125 257
  (Polychromatic418967fa.accept_14_6_13_5_1_534 104 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 125 257 (accept_3_2 103 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 125 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 102 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 125 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 101 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 125 257 (accept_3_2 100 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 125 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 99 125 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 125 257
  (Polychromatic418967fa.accept_10_8_5_7_1_358 98 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 125 257 (accept_3_2 97 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 125 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 96 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 125 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 95 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 125 257 (accept_3_2 94 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 125 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 93 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 125 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 92 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 125 257 (accept_3_2 91 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 125 257 (Polychromatic418967fa.accept_13_12_8_10_1_1879 90 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 125 257 (Polychromatic418967fa.accept_13_11_8_10_1_676 89 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 125 257 (accept_3_2 88 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 125 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 87 125 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 125 257
  (Polychromatic418967fa.accept_15_11_5_2_1_520 86 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 125 257 (accept_3_2 85 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 125 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 84 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 125 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 83 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 125 257 (accept_3_2 82 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 125 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 81 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 125 257
  (Polychromatic418967fa.accept_13_2_8_10_1_1902 80 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 125 257 (accept_3_2 79 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 125 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 78 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 125 257 (Polychromatic418967fa.accept_13_12_8_10_1_1879 77 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 125 257 (accept_3_2 76 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 125 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 75 125 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 125 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 74 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 125 257 (accept_3_2 73 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 125 257 (Polychromatic418967fa.accept_10_2_5_7_1_1124 72 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 125 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 71 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 125 257 (accept_3_2 70 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 125 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 69 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 125 257
  (Polychromatic418967fa.accept_8_4_5_1_1_299 68 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 125 257 (accept_3_2 67 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 125 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 66 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 125 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 65 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 125 257 (accept_3_2 64 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 125 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 63 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 125 257
  (Polychromatic418967fa.accept_10_2_5_7_1_1124 62 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 125 257 (accept_3_2 61 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 125 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 60 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 125 257 (Polychromatic418967fa.accept_13_7_8_10_1_2663 59 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 125 257 (accept_3_2 58 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 125 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 57 125 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 125 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 56 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 125 257 (accept_3_2 55 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 125 257 (Polychromatic418967fa.accept_13_2_8_10_1_1902 54 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 125 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 53 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 125 257 (accept_3_2 52 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 125 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 51 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 125 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 50 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 125 257 (accept_3_2 49 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 125 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 48 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 125 257 (Polychromatic418967fa.accept_9_2_8_5_1_228 47 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 125 257 (accept_3_2 46 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 125 257 (Polychromatic418967fa.accept_24_21_5_17_1_12254 45 125 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 125 257
  (Polychromatic418967fa.accept_8_4_5_1_1_299 44 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 125 257 (accept_3_2 43 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 125 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 42 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 125 257 (Polychromatic418967fa.accept_13_2_8_10_1_1902 41 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 125 257 (accept_3_2 40 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 125 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 39 125 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 125 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 38 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 125 257 (accept_3_2 37 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 125 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 36 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 125 257 (Polychromatic418967fa.accept_16_3_13_1_1_1206 35 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 125 257 (accept_3_2 34 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 125 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 33 125 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 125 257
  (Polychromatic418967fa.accept_7_4_6_5_1_141 32 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 125 257 (accept_3_2 31 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 125 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 30 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 125 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 29 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 125 257 (accept_3_2 28 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 125 257 (Polychromatic418967fa.accept_15_12_5_2_1_2786 27 125 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 125 257
  (Polychromatic418967fa.accept_15_11_5_2_1_520 26 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 125 257 (accept_3_2 25 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 125 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 24 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 125 257 (Polychromatic418967fa.accept_10_3_5_7_1_330 23 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 125 257 (accept_3_2 22 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 125 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 21 125 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 125 257
  (Polychromatic418967fa.accept_8_4_5_1_1_299 20 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 125 257 (accept_3_2 19 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 125 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 18 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 125 257 (Polychromatic418967fa.accept_13_4_8_10_1_671 17 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 125 257 (accept_3_2 16 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 125 257 (Polychromatic418967fa.accept_7_1_6_5_1_39 15 125 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 125 257
  (Polychromatic418967fa.accept_15_14_5_2_1_4761 14 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 125 257 (accept_3_2 13 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 125 257 (Polychromatic418967fa.accept_8_4_5_1_1_299 12 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 125 257 (Polychromatic418967fa.accept_7_4_6_5_1_141 11 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 125 257 (accept_3_2 10 125 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 125 257 (Polychromatic418967fa.accept_16_9_13_1_1_3069 9 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 125 257
  (Polychromatic418967fa.accept_7_1_6_5_1_39 8 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 125 257 (accept_3_2 7 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  125 257 (Polychromatic418967fa.accept_9_6_8_5_1_837 6 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 125 257 (Polychromatic418967fa.accept_13_5_8_10_1_4363 5 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 125 257 (accept_3_2 4 125 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 125 257 (Polychromatic418967fa.accept_9_3_8_5_1_65 3 125 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 125 257
  (Polychromatic418967fa.accept_9_2_8_5_1_228 2 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 125 257 (accept_3_2 1 125 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 125
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 124 257 (allA_of_3_0 124 124 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 123 257
  (allA_succ_of_accept 122 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 122 123 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 123 257 (accept_3_2 121 123 257 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 120 123 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 120 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 123 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 119 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 123 257 (accept_3_2 118 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 123 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 117 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 123 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 116 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 123 257 (accept_3_2 115 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 114 123 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 123 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 113 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 123 257 (accept_3_2 112 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 123 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 111 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 110 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 123 257 (accept_3_2 109 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 108 123 257 (Polychromatic418967fa.accept_11_9_2_4_1_707 108 123 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 123 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 107 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 123 257 (accept_3_2 106 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 123 257 (Polychromatic418967fa.accept_10_5_3_7_1_1108 105 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 123 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 104 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 123 257 (accept_3_2 103 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 123 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 123 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 101 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 123 257 (accept_3_2 100 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 123 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 99 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 98 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 123 257 (accept_3_2 97 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 123 257 (Polychromatic418967fa.accept_10_6_3_7_1_2197 96 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 123 257
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 95 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 123 257 (accept_3_2 94 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 123 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 93 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 123 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 92 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 123 257 (accept_3_2 91 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 123 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 89 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 123 257 (accept_3_2 88 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 123 257 (Polychromatic418967fa.accept_13_9_6_10_1_666 87 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 86 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 123 257 (accept_3_2 85 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 123 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 84 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 123 257
  (Polychromatic418967fa.accept_7_6_4_5_1_314 83 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 123 257 (accept_3_2 82 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 123 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 81 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 123 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 80 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 123 257 (accept_3_2 79 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 123 257
  (Polychromatic418967fa.accept_13_12_6_10_1_667 77 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 123 257 (accept_3_2 76 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 123 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 75 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 74 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 123 257 (accept_3_2 73 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 123 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 72 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 123 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 71 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 123 257 (accept_3_2 70 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 123 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 69 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 123 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 68 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 123 257 (accept_3_2 67 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 123 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 65 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 123 257 (accept_3_2 64 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 123 257 (Polychromatic418967fa.accept_16_15_11_1_1_7767 63 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 123 257 (accept_3_2 61 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 123 257 (Polychromatic418967fa.accept_16_12_11_1_1_4088 60 123 257
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 123 257
  (Polychromatic418967fa.accept_15_14_3_2_1_2811 59 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 123 257 (accept_3_2 58 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 123 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 57 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 123 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 56 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 123 257 (accept_3_2 55 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 123 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 53 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 123 257 (accept_3_2 52 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 123 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 51 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 123 257 (accept_3_2 49 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 123 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 48 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 123 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 47 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 123 257 (accept_3_2 46 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 123 257 (Polychromatic418967fa.accept_10_5_3_7_1_1108 45 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 123 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 44 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 123 257 (accept_3_2 43 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 123 257
  (Polychromatic418967fa.accept_7_6_4_5_1_314 41 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 123 257 (accept_3_2 40 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 123 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 39 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 123 257 (accept_3_2 37 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 123 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 36 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 123 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 35 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 123 257 (accept_3_2 34 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 123 257 (Polychromatic418967fa.accept_12_9_3_5_1_423 33 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 123 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 32 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 123 257 (accept_3_2 31 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 123 257
  (Polychromatic418967fa.accept_7_1_4_5_1_35 29 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 123 257 (accept_3_2 28 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 123 257 (Polychromatic418967fa.accept_7_6_4_5_1_314 27 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 123 257 (accept_3_2 25 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 123 257 (Polychromatic418967fa.accept_10_4_3_7_1_1110 24 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 123 257
  (Polychromatic418967fa.accept_7_2_4_5_1_313 23 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 123 257 (accept_3_2 22 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 123 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 21 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 123 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 20 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 123 257 (accept_3_2 19 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 123 257
  (Polychromatic418967fa.accept_9_8_6_5_1_513 17 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 123 257 (accept_3_2 16 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 123 257 (Polychromatic418967fa.accept_7_1_4_5_1_35 15 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 14 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 123 257 (accept_3_2 13 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 123 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 12 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 123 257
  (Polychromatic418967fa.accept_9_2_6_5_1_227 11 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 123 257 (accept_3_2 10 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  123 257 (Polychromatic418967fa.accept_7_2_4_5_1_313 9 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 123 257 (Polychromatic418967fa.accept_6_2_3_5_1_26 8 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 123 257 (accept_3_2 7 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 123 257 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 123 257
  (Polychromatic418967fa.accept_10_5_3_7_1_1108 5 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 123 257 (accept_3_2 4 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  123 257 (Polychromatic418967fa.accept_9_3_6_5_1_63 3 123 257 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 123 257 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 123 257 (accept_3_2 1 123 257 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 123
  257)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (Polychromatic418967fa.branch_257_segment_000)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


