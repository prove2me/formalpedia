-- Prove2me | Definitions.hex_98.hex_15.Def_Polychromatic418967fa_Branch261_Segment002
-- name    : Polychromatic418967fa_Branch261_Segment002
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:49:28.025276+00:00
-- url     : https://prove2.me/theorems/9815aafa-aae8-4fcd-a8f1-1870efae8369
-- title:
--   Polychromatic branch proof segment
-- statement:
--   Checked segment of the pinned Polychromatic branch proof. Kernel types, definition values and allowed axioms match the original proof.
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/FourThree/Compute.lean

import Definitions.hex_c1.hex_a3.Def_Polychromatic418967fa_Helpers016
import Definitions.hex_94.hex_90.Def_Polychromatic418967fa_Branch261_Segment001
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.defProp false

def Polychromatic418967fa.branch_261_segment_002 : allB 191 261 :=
  allB_succ' 72 190 261 (Eq.refl Bool.true) (allA_succ_of_accept 71 190 261 (accept_3_5 71 190 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 190 261 (Polychromatic418967fa.accept_13_5_8_1_1_2161 70 190 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 190 261
  (Polychromatic418967fa.accept_7_6_1_2_1_230 69 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 190 261 (accept_3_5 68 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 190 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 190 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 66 190 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 190 261 (accept_3_5 65 190 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 190 261 (Polychromatic418967fa.accept_13_12_8_1_1_825 64 190 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 190 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 190 261 (accept_3_5 62 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 190 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 190 261 (Polychromatic418967fa.accept_11_5_3_8_1_454 60 190 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 190 261 (accept_3_5 59 190 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 190 261 (Polychromatic418967fa.accept_13_6_8_1_1_2913 58 190
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 190 261
  (Polychromatic418967fa.accept_13_5_8_1_1_2161 57 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 190 261 (accept_3_5 56 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 190 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 190 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 54 190 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 190 261 (accept_3_5 53 190 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 190 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 52 190 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 190 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 190 261 (accept_3_5 50 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 190 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 190 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 48 190 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 190 261 (accept_3_5 47 190 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 190 261 (Polychromatic418967fa.accept_13_7_8_1_1_2145 46 190 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 190 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 45 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 190 261 (accept_3_5 44 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 190 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 190 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 42 190 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 190 261 (accept_3_5 41 190 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 190 261 (Polychromatic418967fa.accept_24_16_22_21_1_5453 40
  190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 190 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 190 261 (accept_3_5 38 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 190 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 190 261 (Polychromatic418967fa.accept_27_9_1_18_1_15985 36 190 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 190 261 (accept_3_5 35 190 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 190 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 34 190 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 190 261
  (Polychromatic418967fa.accept_13_7_8_1_1_2145 33 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 190 261 (accept_3_5 32 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 190 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 190 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 30 190 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 190 261 (accept_3_5 29 190 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 190 261 (Polychromatic418967fa.accept_11_6_3_8_1_843 28 190
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 190 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 190 261 (accept_3_5 26 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 190 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 190 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 24 190 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 190 261 (accept_3_5 23 190 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 190 261 (Polychromatic418967fa.accept_13_9_8_1_1_824 22 190 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 190 261
  (Polychromatic418967fa.accept_23_21_6_8_1_15984 21 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 190 261 (accept_3_5 20 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 190 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 190 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 190 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 18 190
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 190 261 (accept_3_5 17 190
  261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 190 261
  (Polychromatic418967fa.accept_11_5_3_8_1_454 16 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 190 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 190 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 190 261 (accept_3_5 14 190 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 190 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 190 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 190 261 (Polychromatic418967fa.accept_13_12_8_1_1_825
  12 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 190 261 (accept_3_5 11
  190 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 190 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 10 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 190 261 (Polychromatic418967fa.accept_13_9_8_1_1_824 9 190 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 190 261 (accept_3_5 8 190 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 7 190 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 190 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 190 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 6
  190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 190 261 (accept_3_5 5 190
  261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 190 261
  (Polychromatic418967fa.accept_15_4_10_6_1_2997 4 190 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 190 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 190 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 190 261 (accept_3_5 2 190 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 190 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 190 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 190
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 73 189 261 (Eq.refl Bool.true)
  (allA_succ_of_gcd 72 189 261 9 8 21 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 189 261 (Polychromatic418967fa.accept_11_5_2_8_1_866 71 189 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 189 261 (Polychromatic418967fa.accept_19_13_18_14_1_3522 70
  189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 189 261 3 23 63 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 189 261
  (Polychromatic418967fa.accept_10_8_9_1_1_189 68 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 189 261 (Polychromatic418967fa.accept_19_10_18_14_1_7867 67 189 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 189 261 3 22 63 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 189 261
  (Polychromatic418967fa.accept_10_5_9_1_1_187 65 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 189 261 (Polychromatic418967fa.accept_15_4_9_6_1_627 64 189 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 189 261 9 7 21 29 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 189 261 (Polychromatic418967fa.accept_10_2_9_1_1_185
  62 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 189 261
  (Polychromatic418967fa.accept_14_5_7_9_1_3828 61 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 189 261 3 20 63 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 189 261 (Polychromatic418967fa.accept_15_14_9_6_1_5093 59 189 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 189 261
  (Polychromatic418967fa.accept_10_8_9_1_1_189 58 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 189 261 3 19 63 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 189 261 (Polychromatic418967fa.accept_15_11_9_6_1_1321 56 189 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 189 261
  (Polychromatic418967fa.accept_10_5_9_1_1_187 55 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 189 261 9 6 21 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 189 261 (Polychromatic418967fa.accept_19_15_18_14_1_3564 53 189 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 189 261 (Polychromatic418967fa.accept_10_2_9_1_1_185
  52 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 189 261 3 17 63 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 189 261
  (Polychromatic418967fa.accept_13_11_7_1_1_1386 50 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 189 261 (Polychromatic418967fa.accept_11_5_2_8_1_866 49 189 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 189 261 3 16 63 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 189 261 (Polychromatic418967fa.accept_13_8_7_1_1_1385
  47 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 189 261
  (Polychromatic418967fa.accept_15_1_9_6_1_1323 46 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 189 261 9 5 21 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 189 261 (Polychromatic418967fa.accept_14_2_7_9_1_2937 44 189 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 189 261 (Polychromatic418967fa.accept_22_21_13_19_1_11339 43
  189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 189 261 3 14 63 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 189 261
  (Polychromatic418967fa.accept_15_11_9_6_1_1321 41 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 189 261 (Polychromatic418967fa.accept_14_12_7_9_1_726 40 189 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 189 261 3 13 63 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 189 261 (Polychromatic418967fa.accept_10_8_9_1_1_189
  38 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 189 261
  (Polychromatic418967fa.accept_13_11_7_1_1_1386 37 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 189 261 9 4 21 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 189 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 35 189 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 189 261 (Polychromatic418967fa.accept_13_8_7_1_1_1385 34 189
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 189 261 3 11 63 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 189 261
  (Polychromatic418967fa.accept_10_2_9_1_1_185 32 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 189 261 (Polychromatic418967fa.accept_15_1_9_6_1_1323 31 189 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 189 261 3 10 63 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 189 261 (Polychromatic418967fa.accept_13_3_7_1_1_334
  29 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 189 261
  (Polychromatic418967fa.accept_10_8_9_1_1_189 28 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 189 261 9 3 21 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 189 261 (Polychromatic418967fa.accept_14_12_7_9_1_726 26 189 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 189 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 25 189
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 189 261 3 8 63 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 189 261
  (Polychromatic418967fa.accept_19_4_18_14_1_3630 23 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 189 261 (Polychromatic418967fa.accept_10_2_9_1_1_185 22 189 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 189 261 3 7 63 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 189 261
  (Polychromatic418967fa.accept_19_1_18_14_1_6392 20 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 189 261 (Polychromatic418967fa.accept_13_6_7_1_1_335 19 189 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 189 261 9 2 21 29 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 189 261
  (Polychromatic418967fa.accept_16_1_13_5_1_2280 17 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 189 261 (Polychromatic418967fa.accept_11_5_2_8_1_866 16 189 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 189 261 3 5 63 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 189 261 (Polychromatic418967fa.accept_15_14_9_6_1_5093
  14 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 189 261
  (Polychromatic418967fa.accept_17_13_2_6_1_3683 13 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 189 261 3 4 63 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 189 261 (Polychromatic418967fa.accept_13_11_7_1_1_1386 11 189 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 189 261 (Polychromatic418967fa.accept_16_10_13_5_1_3292 10 189
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 189 261 9 1 21 29 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 189 261
  (Polychromatic418967fa.accept_10_8_9_1_1_189 8 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 189 261 (Polychromatic418967fa.accept_19_7_18_14_1_9185 7 189 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 189 261 3 2 63 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 189 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 5 189 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 189 261
  (Polychromatic418967fa.accept_15_4_9_6_1_627 4 189 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 189 261 3 1 63 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 189 261 (Polychromatic418967fa.accept_10_2_9_1_1_185 2 189 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 189 261 (Polychromatic418967fa.accept_15_1_9_6_1_1323 1 189 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 189
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 74 188 261 (Eq.refl
  Bool.true) (allA_succ_of_accept 73 188 261 (accept_3_4 73 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 188 261 (Polychromatic418967fa.accept_13_7_6_1_1_368 72 188 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 188 261 (Polychromatic418967fa.accept_6_5_2_3_1_81 71 188 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 188 261 (accept_3_4 70 188 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 188 261 (Polychromatic418967fa.accept_10_9_8_1_1_1331
  69 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 188 261
  (Polychromatic418967fa.accept_13_3_6_1_1_3797 68 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 188 261 (accept_3_4 67 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 188 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 66 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 188 261 (Polychromatic418967fa.accept_6_5_2_3_1_81 65 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 188 261 (accept_3_4 64 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 188 261 (Polychromatic418967fa.accept_10_3_8_1_1_182 63 188 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 188 261
  (Polychromatic418967fa.accept_15_2_8_6_1_1340 62 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 188 261 (accept_3_4 61 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 188 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 60 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 188 261 (Polychromatic418967fa.accept_6_5_2_3_1_81 59 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 188 261 (accept_3_4 58 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 188 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 57 188 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 188 261
  (Polychromatic418967fa.accept_16_8_12_5_1_200 56 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 188 261 (accept_3_4 55 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 188 261 (Polychromatic418967fa.accept_12_6_8_9_1_553 54 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 188 261 (Polychromatic418967fa.accept_6_5_2_3_1_81 53 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 188 261 (accept_3_4 52 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 188 261 (Polychromatic418967fa.accept_20_11_8_1_1_13181 51 188 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 188 261
  (Polychromatic418967fa.accept_7_1_6_2_1_18 50 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 188 261 (accept_3_4 49 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 188 261 (Polychromatic418967fa.accept_11_4_1_8_1_1366 48 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 188 261 (Polychromatic418967fa.accept_6_5_2_3_1_81 47 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 188 261 (accept_3_4 46 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 188 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 45 188 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 188 261
  (Polychromatic418967fa.accept_13_5_6_1_1_822 44 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 188 261 (accept_3_4 43 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 188 261 (Polychromatic418967fa.accept_12_6_8_9_1_553 42 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 188 261 (Polychromatic418967fa.accept_6_5_2_3_1_81 41 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 188 261 (accept_3_4 40 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 188 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 39 188 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 188 261
  (Polychromatic418967fa.accept_7_3_6_2_1_90 38 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 188 261 (accept_3_4 37 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 188 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 36 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 188 261 (Polychromatic418967fa.accept_6_5_2_3_1_81 35 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 188 261 (accept_3_4 34 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 188 261 (Polychromatic418967fa.accept_8_1_4_5_1_48 33 188 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 188 261
  (Polychromatic418967fa.accept_7_4_6_2_1_451 32 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 188 261 (accept_3_4 31 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 188 261 (Polychromatic418967fa.accept_12_6_8_9_1_553 30 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 188 261 (Polychromatic418967fa.accept_6_5_2_3_1_81 29 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 188 261 (accept_3_4 28 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 188 261 (Polychromatic418967fa.accept_20_7_8_1_1_5856 27 188 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 188 261
  (Polychromatic418967fa.accept_11_4_1_8_1_1366 26 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 188 261 (accept_3_4 25 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 188 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 24 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 188 261 (Polychromatic418967fa.accept_6_5_2_3_1_81 23 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 188 261 (accept_3_4 22 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 188 261 (Polychromatic418967fa.accept_13_8_6_1_1_3808 21 188 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 188 261
  (Polychromatic418967fa.accept_13_7_6_1_1_368 20 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 188 261 (accept_3_4 19 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 188 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 18 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 188 261 (Polychromatic418967fa.accept_6_5_2_3_1_81 17 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 188 261 (accept_3_4 16 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 188 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 15 188 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 188 261
  (Polychromatic418967fa.accept_15_14_8_6_1_2133 14 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 188 261 (accept_3_4 13 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 188 261 (Polychromatic418967fa.accept_17_12_1_6_1_3680 12 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 188 261 (Polychromatic418967fa.accept_6_5_2_3_1_81 11 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 188 261 (accept_3_4 10 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 188 261 (Polychromatic418967fa.accept_8_1_4_5_1_48 9 188 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 188 261
  (Polychromatic418967fa.accept_7_1_6_2_1_18 8 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 188 261 (accept_3_4 7 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  188 261 (Polychromatic418967fa.accept_12_6_8_9_1_553 6 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 188 261 (Polychromatic418967fa.accept_6_5_2_3_1_81 5 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 188 261 (accept_3_4 4 188 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 188 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 3 188 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 188 261
  (Polychromatic418967fa.accept_13_2_6_1_1_3807 2 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 188 261 (accept_3_4 1 188 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 188
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 75 187 261 (Eq.refl
  Bool.true) (allA_succ_of_accept 74 187 261 (accept_3_5 74 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 187 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 73 187 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 187 261 (Polychromatic418967fa.accept_15_12_7_6_1_4013 72 187
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 187 261 (accept_3_5 71 187
  261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 187 261 (Polychromatic418967fa.accept_4_2_3_1_1_2
  70 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 187 261
  (Polychromatic418967fa.accept_13_4_5_1_1_833 69 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 187 261 (accept_3_5 68 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 187 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 67 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 187 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 187 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 187 261 (accept_3_5 65 187 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 187 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 187 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 187 261
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 63 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 187 261 (accept_3_5 62 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 187 261 (Polychromatic418967fa.accept_13_9_5_1_1_1382 61 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 187 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 60 187 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 187 261 (accept_3_5 59 187 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 187 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 187 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 187 261
  (Polychromatic418967fa.accept_15_12_7_6_1_4013 57 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 187 261 (accept_3_5 56 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 187 261 (Polychromatic418967fa.accept_13_3_5_1_1_2144 55 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 187 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 187 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 187 261 (accept_3_5 53 187 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 187 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 187 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 187 261
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 51 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 187 261 (accept_3_5 50 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 187 261 (Polychromatic418967fa.accept_14_7_5_9_1_2911 49 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 187 261 (Polychromatic418967fa.accept_13_9_5_1_1_1382 48 187 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 187 261 (accept_3_5 47 187 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 187 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 187 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 187 261
  (Polychromatic418967fa.accept_7_3_5_2_1_17 45 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 187 261 (accept_3_5 44 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 187 261 (Polychromatic418967fa.accept_13_4_5_1_1_833 43 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 187 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 187 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 187 261 (accept_3_5 41 187 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 187 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 187 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 187 261
  (Polychromatic418967fa.accept_7_4_5_2_1_243 39 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 187 261 (accept_3_5 38 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 187 261 (Polychromatic418967fa.accept_19_18_16_14_1_2377 37 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 187 261 (Polychromatic418967fa.accept_10_6_7_1_1_1297 36 187 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 187 261 (accept_3_5 35 187 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 187 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 187 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 187 261
  (Polychromatic418967fa.accept_21_12_19_9_1_8442 33 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 187 261 (accept_3_5 32 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 187 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 31 187 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 187 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 187 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 187 261 (accept_3_5 29 187 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 187 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 28
  187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 187 261
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 27 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 187 261 (accept_3_5 26 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 187 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 25 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 187 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 24 187 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 187 261 (accept_3_5 23 187 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 187 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 187 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 187 261
  (Polychromatic418967fa.accept_13_8_5_1_1_1381 21 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 187 261 (accept_3_5 20 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 187 261 (Polychromatic418967fa.accept_13_6_5_1_1_834 19 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 187 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 187 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 187 261 (accept_3_5 17 187 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 187 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 187 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 187 261
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 15 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 187 261 (accept_3_5 14 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 187 261 (Polychromatic418967fa.accept_15_13_7_6_1_682 13 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 187 261 (Polychromatic418967fa.accept_13_12_5_1_1_1383 12 187 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 187 261 (accept_3_5 11 187 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 187 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 187 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 187 261
  (Polychromatic418967fa.accept_13_9_5_1_1_1382 9 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 187 261 (accept_3_5 8 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  187 261 (Polychromatic418967fa.accept_14_7_5_9_1_2911 7 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 187 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 187 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 187 261 (accept_3_5 5 187 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 187 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 187 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 187 261
  (Polychromatic418967fa.accept_7_3_5_2_1_17 3 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 187 261 (accept_3_5 2 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  187 261 (Polychromatic418967fa.accept_15_1_7_6_1_6127 1 187 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 187 261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  76 186 261 (Eq.refl Bool.true) (allA_succ_of_gcd 75 186 261 3 25 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 186 261 (Polychromatic418967fa.accept_12_2_6_9_1_19 74
  186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 186 261
  (Polychromatic418967fa.accept_18_1_6_9_1_2001 73 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 186 261 3 24 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 186 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 186 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 186 261 (Polychromatic418967fa.accept_12_10_6_9_1_549
  70 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 186 261 3 23 62 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 186 261
  (Polychromatic418967fa.accept_7_5_4_2_1_235 68 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 186 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 186 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 186 261 3 22 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 186 261 (Polychromatic418967fa.accept_10_5_6_1_1_836
  65 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 186 261
  (Polychromatic418967fa.accept_11_9_10_8_1_444 64 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 186 261 3 21 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 186 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 62 186 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 186 261 (Polychromatic418967fa.accept_7_5_4_2_1_235
  61 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 186 261 3 20 62 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 186 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 186 261 (Polychromatic418967fa.accept_12_10_6_9_1_549 58 186 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 186 261 3 19 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 186 261 (Polychromatic418967fa.accept_12_8_6_9_1_1608
  56 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 186 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 55 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 186 261 3 18 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 186 261 (Polychromatic418967fa.accept_11_9_10_8_1_444 53 186 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 186 261
  (Polychromatic418967fa.accept_10_2_6_1_1_1296 52 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 186 261 3 17 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 186 261 (Polychromatic418967fa.accept_12_2_6_9_1_19 50 186 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 186 261
  (Polychromatic418967fa.accept_13_10_4_1_1_2142 49 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 186 261 3 16 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 186 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 186 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 186 261 (Polychromatic418967fa.accept_12_10_6_9_1_549
  46 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 186 261 3 15 62 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 186 261
  (Polychromatic418967fa.accept_12_8_6_9_1_1608 44 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 186 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 186 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 186 261 3 14 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 186 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 41
  186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 186 261
  (Polychromatic418967fa.accept_7_5_4_2_1_235 40 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 186 261 3 13 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 186 261 (Polychromatic418967fa.accept_12_2_6_9_1_19 38 186 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 186 261 (Polychromatic418967fa.accept_10_7_6_1_1_486
  37 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 186 261 3 12 62 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 186 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 186 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 34 186 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 186 261 3 11 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 186 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296
  32 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 186 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 31 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 186 261 3 10 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 186 261 (Polychromatic418967fa.accept_13_3_4_1_1_363 29 186 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 186 261 (Polychromatic418967fa.accept_12_4_6_9_1_548
  28 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 186 261 3 9 62 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 186 261
  (Polychromatic418967fa.accept_7_5_4_2_1_235 26 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 186 261 (Polychromatic418967fa.accept_10_5_6_1_1_836 25 186 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 186 261 3 8 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 186 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 23
  186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 186 261
  (Polychromatic418967fa.accept_10_2_6_1_1_1296 22 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 186 261 3 7 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 186 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 20 186 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 186 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 186 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 186 261 3 6 62 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 186 261
  (Polychromatic418967fa.accept_10_7_6_1_1_486 17 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 186 261 (Polychromatic418967fa.accept_12_4_6_9_1_548 16 186 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 186 261 3 5 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 186 261 (Polychromatic418967fa.accept_12_2_6_9_1_19 14
  186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 186 261
  (Polychromatic418967fa.accept_7_6_4_2_1_236 13 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 186 261 3 4 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 186 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 186 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 186 261 (Polychromatic418967fa.accept_12_10_6_9_1_549 10 186
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 186 261 3 3 62 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 186 261
  (Polychromatic418967fa.accept_12_8_6_9_1_1608 8 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 186 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 186 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 186 261 3 2 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 186 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 5 186 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 186 261
  (Polychromatic418967fa.accept_12_4_6_9_1_548 4 186 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 186 261 3 1 62 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 186 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 2 186 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 186 261 (Polychromatic418967fa.accept_18_1_6_9_1_2001 1 186 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 186
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 77 185 261 (Eq.refl
  Bool.true) (allA_succ_of_accept 76 185 261 (accept_3_4 76 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 185 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 75 185 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 185 261 (Polychromatic418967fa.accept_6_2_5_3_1_16 74 185 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 185 261 (accept_3_4 73 185 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 185 261 (Polychromatic418967fa.accept_13_7_3_1_1_814
  72 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 185 261
  (Polychromatic418967fa.accept_7_1_3_2_1_13 71 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 185 261 (accept_3_4 70 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 185 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 69 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 185 261 (Polychromatic418967fa.accept_6_2_5_3_1_16 68 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 185 261 (accept_3_4 67 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 185 261 (Polychromatic418967fa.accept_10_6_5_1_1_482 66 185 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 185 261
  (Polychromatic418967fa.accept_11_10_9_8_1_1974 65 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 185 261 (accept_3_4 64 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 185 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 63 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 185 261 (Polychromatic418967fa.accept_6_2_5_3_1_16 62 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 185 261 (accept_3_4 61 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 185 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 60 185 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 185 261
  (Polychromatic418967fa.accept_10_9_5_1_1_1325 59 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 185 261 (accept_3_4 58 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 185 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 57 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 185 261 (Polychromatic418967fa.accept_6_2_5_3_1_16 56 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 185 261 (accept_3_4 55 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 185 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 54 185 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 185 261
  (Polychromatic418967fa.accept_23_7_1_8_1_7790 53 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 185 261 (accept_3_4 52 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 185 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 51 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 185 261 (Polychromatic418967fa.accept_6_2_5_3_1_16 50 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 185 261 (accept_3_4 49 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 185 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 48 185 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 185 261
  (Polychromatic418967fa.accept_7_5_3_2_1_249 47 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 185 261 (accept_3_4 46 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 185 261 (Polychromatic418967fa.accept_13_6_3_1_1_1413 45 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 185 261 (Polychromatic418967fa.accept_6_2_5_3_1_16 44 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 185 261 (accept_3_4 43 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 185 261 (Polychromatic418967fa.accept_15_12_5_6_1_2148 42 185 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 185 261
  (Polychromatic418967fa.accept_7_6_3_2_1_461 41 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 185 261 (accept_3_4 40 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 185 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325 39 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 185 261 (Polychromatic418967fa.accept_6_2_5_3_1_16 38 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 185 261 (accept_3_4 37 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 185 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 36 185 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 185 261
  (Polychromatic418967fa.accept_20_15_5_1_1_5899 35 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 185 261 (accept_3_4 34 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 185 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 33 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 185 261 (Polychromatic418967fa.accept_6_2_5_3_1_16 32 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 185 261 (accept_3_4 31 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 185 261 (Polychromatic418967fa.accept_13_4_3_1_1_2898 30 185 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 185 261
  (Polychromatic418967fa.accept_7_1_3_2_1_13 29 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 185 261 (accept_3_4 28 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 185 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 27 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 185 261 (Polychromatic418967fa.accept_6_2_5_3_1_16 26 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 185 261 (accept_3_4 25 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 185 261 (Polychromatic418967fa.accept_10_4_5_1_1_497 24 185 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 185 261
  (Polychromatic418967fa.accept_20_3_5_1_1_4391 23 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 185 261 (accept_3_4 22 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 185 261 (Polychromatic418967fa.accept_11_10_9_8_1_1974 21 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 185 261 (Polychromatic418967fa.accept_6_2_5_3_1_16 20 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 185 261 (accept_3_4 19 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 185 261 (Polychromatic418967fa.accept_13_5_3_1_1_1398 18 185 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 185 261
  (Polychromatic418967fa.accept_13_4_3_1_1_2898 17 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 185 261 (accept_3_4 16 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 185 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 15 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 185 261 (Polychromatic418967fa.accept_6_2_5_3_1_16 14 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 185 261 (accept_3_4 13 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 185 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 12 185 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 185 261
  (Polychromatic418967fa.accept_13_11_3_1_1_1397 11 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 185 261 (accept_3_4 10 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  185 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325 9 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 185 261 (Polychromatic418967fa.accept_6_2_5_3_1_16 8 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 185 261 (accept_3_4 7 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 185 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 6 185 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 185 261
  (Polychromatic418967fa.accept_7_5_3_2_1_249 5 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 185 261 (accept_3_4 4 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  185 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 3 185 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 185 261 (Polychromatic418967fa.accept_6_2_5_3_1_16 2 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 185 261 (accept_3_4 1 185 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 185 261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 78 184 261 (Eq.refl Bool.true) (allA_succ_of_accept 77 184 261 (accept_3_5 77 184 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 184 261 (Polychromatic418967fa.accept_16_12_8_5_1_3316 76 184 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 184 261
  (Polychromatic418967fa.accept_10_5_4_1_1_842 75 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 184 261 (accept_3_5 74 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 184 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 184 261 (Polychromatic418967fa.accept_19_15_13_14_1_5015 72 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 184 261 (accept_3_5 71 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 184 261 (Polychromatic418967fa.accept_15_10_4_6_1_2129 70 184
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 184 261
  (Polychromatic418967fa.accept_15_9_4_6_1_3075 69 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 184 261 (accept_3_5 68 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 184 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 184 261 (Polychromatic418967fa.accept_12_6_4_9_1_544 66 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 184 261 (accept_3_5 65 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 184 261 (Polychromatic418967fa.accept_13_12_2_1_1_2909 64 184
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 184 261
  (Polychromatic418967fa.accept_14_7_2_9_1_2093 63 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 184 261 (accept_3_5 62 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 184 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 184 261 (Polychromatic418967fa.accept_14_4_2_9_1_2092 60 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 184 261 (accept_3_5 59 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 184 261 (Polychromatic418967fa.accept_13_6_2_1_1_2137 58 184
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 184 261
  (Polychromatic418967fa.accept_10_7_4_1_1_1319 57 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 184 261 (accept_3_5 56 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 184 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 184 261 (Polychromatic418967fa.accept_12_6_4_9_1_544 54 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 184 261 (accept_3_5 53 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 184 261 (Polychromatic418967fa.accept_16_4_8_5_1_3317 52 184
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 184 261
  (Polychromatic418967fa.accept_13_12_2_1_1_2909 51 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 184 261 (accept_3_5 50 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 184 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 184 261 (Polychromatic418967fa.accept_13_9_2_1_1_813 48 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 184 261 (accept_3_5 47 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 184 261 (Polychromatic418967fa.accept_14_4_2_9_1_2092 46 184
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 184 261
  (Polychromatic418967fa.accept_10_5_4_1_1_842 45 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 184 261 (accept_3_5 44 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 184 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 184 261 (Polychromatic418967fa.accept_12_6_4_9_1_544 42 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 184 261 (accept_3_5 41 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 184 261 (Polychromatic418967fa.accept_15_10_4_6_1_2129 40 184
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 184 261
  (Polychromatic418967fa.accept_14_11_2_9_1_5873 39 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 184 261 (accept_3_5 38 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 184 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 184 261 (Polychromatic418967fa.accept_16_4_8_5_1_3317 36 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 184 261 (accept_3_5 35 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 184 261 (Polychromatic418967fa.accept_19_15_13_14_1_5015 34
  184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 184 261
  (Polychromatic418967fa.accept_18_15_4_9_1_4204 33 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 184 261 (accept_3_5 32 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 184 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 184 261 (Polychromatic418967fa.accept_12_6_4_9_1_544 30 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 184 261 (accept_3_5 29 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 184 261 (Polychromatic418967fa.accept_15_13_4_6_1_3046 28 184
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 184 261
  (Polychromatic418967fa.accept_10_7_4_1_1_1319 27 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 184 261 (accept_3_5 26 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 184 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 184 261 (Polychromatic418967fa.accept_15_9_4_6_1_3075 24 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 184 261 (accept_3_5 23 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 184 261 (Polychromatic418967fa.accept_13_9_2_1_1_813 22 184
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 184 261
  (Polychromatic418967fa.accept_14_7_2_9_1_2093 21 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 184 261 (accept_3_5 20 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 184 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 184 261 (Polychromatic418967fa.accept_12_6_4_9_1_544 18 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 184 261 (accept_3_5 17 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 184 261 (Polychromatic418967fa.accept_13_3_2_1_1_2907 16 184
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 184 261
  (Polychromatic418967fa.accept_10_5_4_1_1_842 15 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 184 261 (accept_3_5 14 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 184 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 184 261 (Polychromatic418967fa.accept_13_12_2_1_1_2909 12 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 184 261 (accept_3_5 11 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 184 261 (Polychromatic418967fa.accept_15_10_4_6_1_2129 10 184
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 184 261
  (Polychromatic418967fa.accept_13_9_2_1_1_813 9 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 184 261 (accept_3_5 8 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  184 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 184 261 (Polychromatic418967fa.accept_12_6_4_9_1_544 6 184 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 184 261 (accept_3_5 5 184 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 184 261 (Polychromatic418967fa.accept_14_4_2_9_1_2092 4 184 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 184 261
  (Polychromatic418967fa.accept_13_3_2_1_1_2907 3 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 184 261 (accept_3_5 2 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  184 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 184 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 184 261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 79 183 261 (Eq.refl Bool.true) (allA_succ_of_gcd 78 183 261 3 26 61 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 183 261
  (Polychromatic418967fa.accept_12_5_3_9_1_541 77 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 183 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 76 183 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 183 261 3 25 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 183 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 74
  183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 183 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 73 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 183 261 3 24 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 183 261 (Polychromatic418967fa.accept_12_11_3_9_1_1630 71 183 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 183 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 70 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 183 261 3 23 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 183 261 (Polychromatic418967fa.accept_10_8_3_1_1_1316 68 183 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 183 261
  (Polychromatic418967fa.accept_12_7_3_9_1_999 67 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 183 261 3 22 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 183 261 (Polychromatic418967fa.accept_12_5_3_9_1_541 65 183 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 183 261 (Polychromatic418967fa.accept_14_8_1_9_1_2085
  64 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 183 261 3 21 61 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 183 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 183 261 (Polychromatic418967fa.accept_12_1_3_9_1_174 61 183 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 183 261 3 20 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 183 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 59
  183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 183 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 58 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 183 261 3 19 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 183 261 (Polychromatic418967fa.accept_15_11_3_6_1_1306 56 183 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 183 261
  (Polychromatic418967fa.accept_7_6_1_2_1_230 55 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 183 261 3 18 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 183 261 (Polychromatic418967fa.accept_12_5_3_9_1_541 53 183 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 183 261 (Polychromatic418967fa.accept_7_3_1_2_1_247
  52 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 183 261 3 17 61 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 183 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 183 261 (Polychromatic418967fa.accept_12_1_3_9_1_174 49 183 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 183 261 3 16 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 183 261 (Polychromatic418967fa.accept_12_11_3_9_1_1630
  47 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 183 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 46 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 183 261 3 15 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 183 261 (Polychromatic418967fa.accept_16_12_7_5_1_1412 44 183 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 183 261
  (Polychromatic418967fa.accept_12_7_3_9_1_999 43 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 183 261 3 14 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 183 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 41 183 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 183 261
  (Polychromatic418967fa.accept_15_10_3_6_1_3042 40 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 183 261 3 13 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 183 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 183 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 183 261 (Polychromatic418967fa.accept_11_4_7_8_1_1926
  37 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 183 261 3 12 61 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 183 261
  (Polychromatic418967fa.accept_12_11_3_9_1_1630 35 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 183 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 183 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 183 261 3 11 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 183 261 (Polychromatic418967fa.accept_10_2_3_1_1_481
  32 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 183 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 31 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 183 261 3 10 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 183 261 (Polychromatic418967fa.accept_12_5_3_9_1_541 29 183 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 183 261 (Polychromatic418967fa.accept_10_8_3_1_1_1316
  28 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 183 261 3 9 61 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 183 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 183 261 (Polychromatic418967fa.accept_12_1_3_9_1_174 25 183 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 183 261 3 8 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 183 261 (Polychromatic418967fa.accept_12_11_3_9_1_1630
  23 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 183 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 22 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 183 261 3 7 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 183 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 20 183 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 183 261 (Polychromatic418967fa.accept_12_7_3_9_1_999 19 183
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 183 261 3 6 61 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 183 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 17 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 183 261 (Polychromatic418967fa.accept_15_1_3_6_1_621 16 183 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 183 261 3 5 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 183 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 14
  183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 183 261
  (Polychromatic418967fa.accept_7_6_1_2_1_230 13 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 183 261 3 4 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 183 261 (Polychromatic418967fa.accept_12_11_3_9_1_1630 11 183 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 183 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 183 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 183 261 3 3 61 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 183 261
  (Polychromatic418967fa.accept_10_8_3_1_1_1316 8 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 183 261 (Polychromatic418967fa.accept_12_7_3_9_1_999 7 183 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 183 261 3 2 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 183 261 (Polychromatic418967fa.accept_12_5_3_9_1_541 5 183 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 183 261
  (Polychromatic418967fa.accept_11_4_7_8_1_1926 4 183 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 183 261 3 1 61 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 183 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 183 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 183 261 (Polychromatic418967fa.accept_12_1_3_9_1_174 1 183 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 183
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 80 182 261 (Eq.refl
  Bool.true) (allA_succ_of_accept 79 182 261 (accept_3_4 79 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 182 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 78 182 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 182 261 (Polychromatic418967fa.accept_6_5_2_3_1_81 77 182 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 182 261 (accept_3_4 76 182 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 182 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 75
  182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 182 261
  (Polychromatic418967fa.accept_19_17_11_14_1_7858 74 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 182 261 (accept_3_4 73 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 182 261 (Polychromatic418967fa.accept_15_12_2_6_1_2127 72 182 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 182 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 182 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 182 261 (accept_3_4 70 182 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 182 261 (Polychromatic418967fa.accept_10_9_2_1_1_840
  69 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 182 261
  (Polychromatic418967fa.accept_15_8_2_6_1_2125 68 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 182 261 (accept_3_4 67 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 182 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 66 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 182 261 (Polychromatic418967fa.accept_6_5_2_3_1_81 65 182 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 182 261 (accept_3_4 64 182 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 182 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 182 261
  (Polychromatic418967fa.accept_17_11_12_6_1_6070 62 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 182 261 (accept_3_4 61 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 182 261 (Polychromatic418967fa.accept_18_6_2_9_1_3056 60 182 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 182 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 182 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 182 261 (accept_3_4 58 182 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 182 261
  (Polychromatic418967fa.accept_15_12_2_6_1_2127 57 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 182 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 56 182 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 182 261 (accept_3_4 55 182 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 182 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 54 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 182 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 53 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 182 261 (accept_3_4 52 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 182 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 182 261 (Polychromatic418967fa.accept_27_23_20_18_1_8273 50 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 182 261 (accept_3_4 49 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 182 261 (Polychromatic418967fa.accept_21_6_14_9_1_6854 48 182
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 182 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 182 261 (accept_3_4 46 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 182 261 (Polychromatic418967fa.accept_17_11_12_6_1_6070 45 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 182 261 (Polychromatic418967fa.accept_17_10_12_6_1_4917 44 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 182 261 (accept_3_4 43 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 182 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 42 182
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 182 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 41 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 182 261 (accept_3_4 40 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 182 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 182 261 (Polychromatic418967fa.accept_15_8_2_6_1_2125 38 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 182 261 (accept_3_4 37 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 182 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 36 182
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 182 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 182 261 (accept_3_4 34 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 182 261 (Polychromatic418967fa.accept_10_3_2_1_1_839 33 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 182 261 (Polychromatic418967fa.accept_24_8_14_21_1_10947 32 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 182 261 (accept_3_4 31 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 182 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 30 182
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 182 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 29 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 182 261 (accept_3_4 28 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 182 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 182 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 26 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 182 261 (accept_3_4 25 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 182 261 (Polychromatic418967fa.accept_18_6_2_9_1_3056 24 182
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 182 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 182 261 (accept_3_4 22 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 182 261 (Polychromatic418967fa.accept_18_3_2_9_1_1013 21 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 182 261 (Polychromatic418967fa.accept_16_4_6_5_1_2245 20 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 182 261 (accept_3_4 19 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 182 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 18 182
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 182 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 17 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 182 261 (accept_3_4 16 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 182 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 182 261 (Polychromatic418967fa.accept_11_3_6_8_1_1924 14 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 182 261 (accept_3_4 13 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 182 261 (Polychromatic418967fa.accept_15_12_2_6_1_2127 12 182
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 182 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 11 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 182 261 (accept_3_4 10 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  182 261 (Polychromatic418967fa.accept_10_9_2_1_1_840 9 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 182 261 (Polychromatic418967fa.accept_15_8_2_6_1_2125 8 182 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 182 261 (accept_3_4 7 182 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 182 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 6 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 182 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 5 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 182 261 (accept_3_4 4 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  182 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 182 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 182 261 (Polychromatic418967fa.accept_17_2_12_6_1_3737 2 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 182 261 (accept_3_4 1 182 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 182
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 81 181 261 (Eq.refl
  Bool.true) (allA_succ_of_accept 80 181 261 (accept_3_5 80 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 181 261 (Polychromatic418967fa.accept_11_2_5_8_1_470 79 181 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 181 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 78 181 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 181 261 (accept_3_5 77 181 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 181 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 76
  181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 181 261
  (Polychromatic418967fa.accept_12_3_1_9_1_202 75 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 181 261 (accept_3_5 74 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 181 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 73 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 181 261 (Polychromatic418967fa.accept_17_4_11_6_1_3730 72 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 181 261 (accept_3_5 71 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 181 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 70 181 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 181 261
  (Polychromatic418967fa.accept_11_3_5_8_1_458 69 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 181 261 (accept_3_5 68 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 181 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 67 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 181 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 66 181 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 181 261 (accept_3_5 65 181 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 181 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 181 261
  (Polychromatic418967fa.accept_12_3_1_9_1_202 63 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 181 261 (accept_3_5 62 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 181 261 (Polychromatic418967fa.accept_19_4_10_14_1_7833 61 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 181 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 60 181 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 181 261 (accept_3_5 59 181 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 181 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 58 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 181 261
  (Polychromatic418967fa.accept_7_1_6_2_1_18 57 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 181 261 (accept_3_5 56 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 181 261 (Polychromatic418967fa.accept_15_10_1_6_1_3033 55 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 181 261 (Polychromatic418967fa.accept_13_2_12_1_1_343 54 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 181 261 (accept_3_5 53 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 181 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 181 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 181 261
  (Polychromatic418967fa.accept_12_3_1_9_1_202 51 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 181 261 (accept_3_5 50 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 181 261 (Polychromatic418967fa.accept_21_7_13_9_1_6937 49 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 181 261 (Polychromatic418967fa.accept_15_3_1_6_1_206 48 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 181 261 (accept_3_5 47 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 181 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 181 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 181 261
  (Polychromatic418967fa.accept_7_3_6_2_1_90 45 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 181 261 (accept_3_5 44 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 181 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 43 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 181 261 (Polychromatic418967fa.accept_18_6_1_9_1_5551 42 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 181 261 (accept_3_5 41 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 181 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 181 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 181 261
  (Polychromatic418967fa.accept_7_4_6_2_1_451 39 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 181 261 (accept_3_5 38 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 181 261 (Polychromatic418967fa.accept_13_11_12_1_1_2154 37 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 181 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 36 181 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 181 261 (accept_3_5 35 181 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 181 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 181 261
  (Polychromatic418967fa.accept_15_3_1_6_1_206 33 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 181 261 (accept_3_5 32 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 181 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 31 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 181 261 (Polychromatic418967fa.accept_17_13_11_6_1_4837 30 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 181 261 (accept_3_5 29 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 181 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 181 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 181 261
  (Polychromatic418967fa.accept_12_3_1_9_1_202 27 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 181 261 (accept_3_5 26 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 181 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 25 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 181 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 24 181 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 181 261 (accept_3_5 23 181 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 181 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 181 261
  (Polychromatic418967fa.accept_13_8_12_1_1_4662 21 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 181 261 (accept_3_5 20 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 181 261 (Polychromatic418967fa.accept_23_19_20_8_1_11123 19 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 181 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 18 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 181 261 (accept_3_5 17 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 181 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 181 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 181 261
  (Polychromatic418967fa.accept_7_1_6_2_1_18 15 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 181 261 (accept_3_5 14 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 181 261 (Polychromatic418967fa.accept_11_2_5_8_1_470 13 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 181 261 (Polychromatic418967fa.accept_17_12_11_6_1_3729 12 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 181 261 (accept_3_5 11 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 181 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 181 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 181 261
  (Polychromatic418967fa.accept_15_9_1_6_1_657 9 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 181 261 (accept_3_5 8 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  181 261 (Polychromatic418967fa.accept_15_7_1_6_1_6150 7 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 181 261 (Polychromatic418967fa.accept_18_6_1_9_1_5551 6 181 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 181 261 (accept_3_5 5 181 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 181 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 181 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 181 261
  (Polychromatic418967fa.accept_7_3_6_2_1_90 3 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 181 261 (accept_3_5 2 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  181 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 1 181 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 181 261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 82 180 261 (Eq.refl Bool.true) (allA_succ_of_gcd 81 180 261 9 9 20 29 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 180 261
  (Polychromatic418967fa.accept_7_3_5_2_1_17 80 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 180 261 (Polychromatic418967fa.accept_16_15_4_5_1_1411 79 180 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 180 261 3 26 60 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 180 261
  (Polychromatic418967fa.accept_13_12_11_1_1_2920 77 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 180 261 (Polychromatic418967fa.accept_16_12_4_5_1_2273 76 180 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 180 261 3 25 60 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 180 261
  (Polychromatic418967fa.accept_7_4_5_2_1_243 74 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 180 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 73 180 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 180 261 9 8 20 29 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 180 261 (Polychromatic418967fa.accept_21_8_12_9_1_9980
  71 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 180 261
  (Polychromatic418967fa.accept_16_6_4_5_1_2272 70 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 180 261 3 23 60 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 180 261 (Polychromatic418967fa.accept_13_3_11_1_1_2122 68 180 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 180 261
  (Polychromatic418967fa.accept_7_4_5_2_1_243 67 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 180 261 3 22 60 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 180 261 (Polychromatic418967fa.accept_8_1_4_5_1_48 65 180 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 180 261
  (Polychromatic418967fa.accept_13_12_11_1_1_2920 64 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 63 180 261 9 7 20 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 62 180 261 (Polychromatic418967fa.accept_11_7_4_8_1_1371 62 180 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 180 261
  (Polychromatic418967fa.accept_13_9_11_1_1_1375 61 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 180 261 3 20 60 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 180 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 59 180 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 180 261 (Polychromatic418967fa.accept_19_1_9_14_1_526
  58 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 180 261 3 19 60 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 180 261
  (Polychromatic418967fa.accept_11_1_4_8_1_1918 56 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 180 261 (Polychromatic418967fa.accept_13_3_11_1_1_2122 55 180 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 180 261 9 6 20 29 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 180 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 53
  180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 180 261
  (Polychromatic418967fa.accept_7_3_5_2_1_17 52 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 180 261 3 17 60 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 180 261 (Polychromatic418967fa.accept_17_16_10_6_1_7313 50 180 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 180 261
  (Polychromatic418967fa.accept_8_1_4_5_1_48 49 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 180 261 3 16 60 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 180 261 (Polychromatic418967fa.accept_13_8_11_1_1_3789 47 180 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 180 261
  (Polychromatic418967fa.accept_7_4_5_2_1_243 46 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 180 261 9 5 20 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 180 261 (Polychromatic418967fa.accept_16_12_4_5_1_2273 44 180 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 180 261 (Polychromatic418967fa.accept_19_5_9_14_1_3505 43 180
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 180 261 3 14 60 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 180 261
  (Polychromatic418967fa.accept_8_1_4_5_1_48 41 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 180 261 (Polychromatic418967fa.accept_11_7_4_8_1_1371 40 180 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 180 261 3 13 60 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 180 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 38
  180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 180 261
  (Polychromatic418967fa.accept_21_16_12_9_1_2475 37 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 36 180 261 9 4 20 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 35 180 261 (Polychromatic418967fa.accept_13_9_11_1_1_1375 35 180 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 180 261
  (Polychromatic418967fa.accept_11_1_4_8_1_1918 34 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 180 261 3 11 60 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 180 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 32 180 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 180 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 31
  180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 180 261 3 10 60 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 180 261
  (Polychromatic418967fa.accept_11_7_4_8_1_1371 29 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 180 261 (Polychromatic418967fa.accept_16_12_4_5_1_2273 28 180 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 180 261 9 3 20 29 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 180 261
  (Polychromatic418967fa.accept_21_5_12_9_1_11589 26 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 180 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 25 180 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 180 261 3 8 60 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 180 261
  (Polychromatic418967fa.accept_11_1_4_8_1_1918 23 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 180 261 (Polychromatic418967fa.accept_13_9_11_1_1_1375 22 180 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 180 261 3 7 60 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 180 261 (Polychromatic418967fa.accept_13_7_11_1_1_2903
  20 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 180 261
  (Polychromatic418967fa.accept_21_19_12_9_1_9957 19 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 18 180 261 9 2 20 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 17 180 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 17 180 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 180 261
  (Polychromatic418967fa.accept_13_3_11_1_1_2122 16 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 180 261 3 5 60 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 180 261 (Polychromatic418967fa.accept_25_14_5_11_1_15983 14 180 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 180 261
  (Polychromatic418967fa.accept_21_13_12_9_1_5323 13 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 180 261 3 4 60 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 180 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 11 180 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 180 261
  (Polychromatic418967fa.accept_7_3_5_2_1_17 10 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 180 261 9 1 20 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 180 261 (Polychromatic418967fa.accept_13_8_11_1_1_3789 8 180 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 180 261 (Polychromatic418967fa.accept_11_7_4_8_1_1371 7 180 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 180 261 3 2 60 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 180 261
  (Polychromatic418967fa.accept_19_5_9_14_1_3505 5 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 180 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 4 180 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 180 261 3 1 60 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 180 261 (Polychromatic418967fa.accept_21_2_12_9_1_5324 2 180 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 180 261
  (Polychromatic418967fa.accept_8_1_4_5_1_48 1 180 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 180 261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 83 179
  261 (Eq.refl Bool.true) (allA_succ_of_accept 82 179 261 (accept_3_4 82 179 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 179 261 (Polychromatic418967fa.accept_19_5_8_14_1_6384 81 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 179 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 80 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 179 261 (accept_3_4 79 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 179 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 179 261 (Polychromatic418967fa.accept_22_11_3_19_1_12888 77 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 179 261 (accept_3_4 76 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 179 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 75 179 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 179 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 179 261 (accept_3_4 73 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 179 261 (Polychromatic418967fa.accept_10_2_9_1_1_185 72 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 179 261 (Polychromatic418967fa.accept_11_5_3_8_1_454 71 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 179 261 (accept_3_4 70 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 179 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 69 179 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 179 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 68 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 179 261 (accept_3_4 67 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 179 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 179 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 65 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 179 261 (accept_3_4 64 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 179 261 (Polychromatic418967fa.accept_12_3_11_9_1_193 63 179
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 179 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 179 261 (accept_3_4 61 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 179 261 (Polychromatic418967fa.accept_11_5_3_8_1_454 60 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 179 261 (Polychromatic418967fa.accept_17_8_9_6_1_7330 59 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 179 261 (accept_3_4 58 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 179 261 (Polychromatic418967fa.accept_21_15_11_9_1_2470 57 179
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 179 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 56 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 179 261 (accept_3_4 55 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 179 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 179 261 (Polychromatic418967fa.accept_15_8_14_6_1_3003 53 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 179 261 (accept_3_4 52 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 179 261 (Polychromatic418967fa.accept_12_3_11_9_1_193 51 179
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 179 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 179 261 (accept_3_4 49 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 179 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 48 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 179 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 47 179 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 179 261 (accept_3_4 46 179 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 179 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 45 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 179 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 179 261 (accept_3_4 43 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 179 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 179 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 41 179 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 179 261 (accept_3_4 40 179 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 179 261 (Polychromatic418967fa.accept_11_6_3_8_1_843 39 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 179 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 179 261 (accept_3_4 37 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 179 261 (Polychromatic418967fa.accept_21_15_11_9_1_2470 36 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 179 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 35 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 179 261 (accept_3_4 34 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 179 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 33 179 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 179 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 179 261 (accept_3_4 31 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 179 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 179 261 (Polychromatic418967fa.accept_22_7_3_19_1_8158 29 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 179 261 (accept_3_4 28 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 179 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 27 179 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 179 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 179 261 (accept_3_4 25 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 179 261 (Polychromatic418967fa.accept_13_11_10_1_1_1409 24 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 179 261 (Polychromatic418967fa.accept_15_8_14_6_1_3003 23 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 179 261 (accept_3_4 22 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 179 261 (Polychromatic418967fa.accept_19_2_8_14_1_3648 21 179
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 179 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 179 261 (accept_3_4 19 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 179 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 179 261 (Polychromatic418967fa.accept_11_6_3_8_1_843 17 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 179 261 (accept_3_4 16 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 179 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 15 179
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 179 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 179 261 (accept_3_4 13 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 179 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 12 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 179 261 (Polychromatic418967fa.accept_13_11_10_1_1_1409 11 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 179 261 (accept_3_4 10 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 179 261 (Polychromatic418967fa.accept_13_9_10_1_1_1389 9 179
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 179 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 179 261 (accept_3_4 7 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  179 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 179 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 5 179 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 179 261 (accept_3_4 4 179 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 179 261 (Polychromatic418967fa.accept_12_3_11_9_1_193 3 179 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 179 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 179 261 (accept_3_4 1 179 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 179
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 84 178 261 (Eq.refl
  Bool.true) (allA_succ_of_accept 83 178 261 (accept_3_5 83 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 178 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 82 178 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 178 261 (Polychromatic418967fa.accept_21_18_10_9_1_5297 81 178
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 178 261 (accept_3_5 80 178
  261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 178 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 79 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 178 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 78 178 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 178 261 (accept_3_5 77 178 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 178 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 76 178 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 178 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 75
  178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 178 261 (accept_3_5 74
  178 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 178 261
  (Polychromatic418967fa.accept_6_1_4_3_1_14 73 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 178 261 (Polychromatic418967fa.accept_19_15_7_14_1_11879 72 178 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 178 261 (accept_3_5 71 178 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 178 261 (Polychromatic418967fa.accept_13_5_9_1_1_1405 70 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 178 261
  (Polychromatic418967fa.accept_7_6_3_2_1_461 69 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 178 261 (accept_3_5 68 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 178 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 178 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 66 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 178 261 (accept_3_5 65 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 178 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 64 178 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 178 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 178 261 (accept_3_5 62 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 178 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 178 261 (Polychromatic418967fa.accept_11_5_2_8_1_866 60 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 178 261 (accept_3_5 59 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 178 261 (Polychromatic418967fa.accept_13_6_9_1_1_5604 58 178
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 178 261
  (Polychromatic418967fa.accept_7_1_3_2_1_13 57 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 178 261 (accept_3_5 56 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 178 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 178 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 54 178 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 178 261 (accept_3_5 53 178 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 178 261 (Polychromatic418967fa.accept_15_7_13_6_1_696 52 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 178 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 178 261 (accept_3_5 50 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 178 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 178 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 48 178 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 178 261 (accept_3_5 47 178 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 178 261 (Polychromatic418967fa.accept_19_8_7_14_1_13279 46 178 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 178 261
  (Polychromatic418967fa.accept_13_6_9_1_1_5604 45 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 178 261 (accept_3_5 44 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 178 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 178 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 42 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 178 261 (accept_3_5 41 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 178 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 40 178 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 178 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 178 261 (accept_3_5 38 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 178 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 178 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 36 178 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 178 261 (accept_3_5 35 178 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 178 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 34 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 178 261
  (Polychromatic418967fa.accept_7_5_3_2_1_249 33 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 178 261 (accept_3_5 32 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 178 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 178 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 30 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 178 261 (accept_3_5 29 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 178 261 (Polychromatic418967fa.accept_13_2_9_1_1_67 28 178 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 178 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 178 261 (accept_3_5 26 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 178 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 178 261 (Polychromatic418967fa.accept_13_11_9_1_1_1407 24 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 178 261 (accept_3_5 23 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 178 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 22 178 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 178 261
  (Polychromatic418967fa.accept_13_8_9_1_1_2147 21 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 178 261 (accept_3_5 20 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 178 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 178 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 18 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 178 261 (accept_3_5 17 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 178 261 (Polychromatic418967fa.accept_11_5_2_8_1_866 16 178
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 178 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 178 261 (accept_3_5 14 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 178 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 178 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 12 178 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 178 261 (accept_3_5 11 178 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 178 261 (Polychromatic418967fa.accept_13_10_9_1_1_5609 10 178 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 178 261
  (Polychromatic418967fa.accept_10_9_8_1_1_1331 9 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 178 261 (accept_3_5 8 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  178 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 178 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 6 178 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 178 261 (accept_3_5 5 178 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 178 261 (Polychromatic418967fa.accept_15_4_13_6_1_642 4 178 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 178 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 3 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 178 261 (accept_3_5 2 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  178 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 178 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 178 261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 85 177 261 (Eq.refl Bool.true) (allA_succ_of_gcd 84 177 261 3 28 59 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 177 261
  (Polychromatic418967fa.accept_13_5_8_1_1_2161 83 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 177 261 (Polychromatic418967fa.accept_15_7_12_6_1_1327 82 177 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 177 261 3 27 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 177 261 (Polychromatic418967fa.accept_15_5_12_6_1_639
  80 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 177 261
  (Polychromatic418967fa.accept_16_15_1_5_1_2265 79 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 177 261 3 26 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 177 261 (Polychromatic418967fa.accept_13_12_8_1_1_825 77 177 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 177 261
  (Polychromatic418967fa.accept_8_4_1_5_1_186 76 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 177 261 3 25 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 177 261 (Polychromatic418967fa.accept_10_4_7_1_1_471 74 177 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 177 261 (Polychromatic418967fa.accept_16_9_1_5_1_2282
  73 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 177 261 3 24 59 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 177 261
  (Polychromatic418967fa.accept_13_6_8_1_1_2913 71 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 177 261 (Polychromatic418967fa.accept_11_4_1_8_1_1366 70 177 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 177 261 3 23 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 177 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 68
  177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 177 261
  (Polychromatic418967fa.accept_15_7_12_6_1_1327 67 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 177 261 3 22 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 177 261 (Polychromatic418967fa.accept_15_5_12_6_1_639 65 177 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 177 261
  (Polychromatic418967fa.accept_10_4_7_1_1_471 64 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 177 261 3 21 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 177 261 (Polychromatic418967fa.accept_15_2_12_6_1_3063 62 177 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 177 261
  (Polychromatic418967fa.accept_13_9_8_1_1_824 61 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 177 261 3 20 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 177 261 (Polychromatic418967fa.accept_11_4_1_8_1_1366 59 177 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 177 261
  (Polychromatic418967fa.accept_13_6_8_1_1_2913 58 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 177 261 3 19 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 177 261 (Polychromatic418967fa.accept_10_6_7_1_1_1297 56 177 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 177 261
  (Polychromatic418967fa.accept_15_10_12_6_1_3000 55 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 54 177 261 3 18 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 53 177 261 (Polychromatic418967fa.accept_18_17_15_9_1_5542 53 177 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 177 261
  (Polychromatic418967fa.accept_8_4_1_5_1_186 52 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 177 261 3 17 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 177 261 (Polychromatic418967fa.accept_13_11_8_1_1_3815 50 177 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 177 261
  (Polychromatic418967fa.accept_19_11_6_14_1_6362 49 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 48 177 261 3 16 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 47 177 261 (Polychromatic418967fa.accept_15_2_12_6_1_3063 47 177 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 177 261
  (Polychromatic418967fa.accept_10_6_7_1_1_1297 46 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 177 261 3 15 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 177 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 44 177 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 177 261
  (Polychromatic418967fa.accept_19_5_6_14_1_5010 43 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 177 261 3 14 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 177 261 (Polychromatic418967fa.accept_16_9_1_5_1_2282 41 177 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 177 261
  (Polychromatic418967fa.accept_15_10_12_6_1_3000 40 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 39 177 261 3 13 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 38 177 261 (Polychromatic418967fa.accept_13_12_8_1_1_825 38 177 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 177 261
  (Polychromatic418967fa.accept_11_4_1_8_1_1366 37 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 177 261 3 12 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 177 261 (Polychromatic418967fa.accept_13_9_8_1_1_824 35 177 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 177 261 (Polychromatic418967fa.accept_10_4_7_1_1_471
  34 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 177 261 3 11 59 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 177 261
  (Polychromatic418967fa.accept_13_6_8_1_1_2913 32 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 177 261 (Polychromatic418967fa.accept_13_5_8_1_1_2161 31 177 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 177 261 3 10 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 177 261 (Polychromatic418967fa.accept_16_13_1_5_1_5469
  29 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 177 261
  (Polychromatic418967fa.accept_8_4_1_5_1_186 28 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 177 261 3 9 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 177 261 (Polychromatic418967fa.accept_10_6_7_1_1_1297 26 177 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 177 261 (Polychromatic418967fa.accept_13_12_8_1_1_825 25 177
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 177 261 3 8 59 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 177 261
  (Polychromatic418967fa.accept_18_5_15_9_1_1919 23 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 177 261 (Polychromatic418967fa.accept_13_9_8_1_1_824 22 177 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 177 261 3 7 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 177 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 20
  177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 177 261
  (Polychromatic418967fa.accept_13_6_8_1_1_2913 19 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 177 261 3 6 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 177 261 (Polychromatic418967fa.accept_15_2_12_6_1_3063 17 177 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 177 261 (Polychromatic418967fa.accept_10_6_7_1_1_1297 16 177
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 177 261 3 5 59 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 177 261
  (Polychromatic418967fa.accept_10_4_7_1_1_471 14 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 177 261 (Polychromatic418967fa.accept_16_13_1_5_1_5469 13 177 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 177 261 3 4 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 177 261 (Polychromatic418967fa.accept_13_11_8_1_1_3815
  11 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 177 261
  (Polychromatic418967fa.accept_15_10_12_6_1_3000 10 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 9 177 261 3 3 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 8 177 261 (Polychromatic418967fa.accept_19_8_6_14_1_5009 8 177 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 177 261 (Polychromatic418967fa.accept_13_7_8_1_1_2145
  7 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 177 261 3 2 59 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 177 261
  (Polychromatic418967fa.accept_13_5_8_1_1_2161 5 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 177 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 4 177 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 177 261 3 1 59 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 177 261 (Polychromatic418967fa.accept_15_2_12_6_1_3063 2 177 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 177 261
  (Polychromatic418967fa.accept_19_1_6_14_1_15982 1 177 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 177 261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 86
  176 261 (Eq.refl Bool.true) (allA_succ_of_accept 85 176 261 (accept_3_4 85 176 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 176 261 (Polychromatic418967fa.accept_13_6_7_1_1_335 84 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 176 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 83 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 176 261 (accept_3_4 82 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 176 261 (Polychromatic418967fa.accept_13_3_7_1_1_334 81 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 176 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 80 176 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 176 261 (accept_3_4 79 176 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 176 261 (Polychromatic418967fa.accept_12_6_8_9_1_553 78 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 176 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 77 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 176 261 (accept_3_4 76 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 176 261 (Polychromatic418967fa.accept_10_5_6_1_1_836 75 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 176 261 (Polychromatic418967fa.accept_19_17_5_14_1_3587 74 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 176 261 (accept_3_4 73 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 176 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 72 176
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 176 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 71 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 176 261 (accept_3_4 70 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 176 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 69 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 176 261 (Polychromatic418967fa.accept_13_3_7_1_1_334 68 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 176 261 (accept_3_4 67 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 176 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 66 176 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 176 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 65 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 176 261 (accept_3_4 64 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 176 261 (Polychromatic418967fa.accept_13_11_7_1_1_1386 63 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 176 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 62 176 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 176 261 (accept_3_4 61 176 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 176 261 (Polychromatic418967fa.accept_13_8_7_1_1_1385 60 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 176 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 59 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 176 261 (accept_3_4 58 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 176 261 (Polychromatic418967fa.accept_10_7_6_1_1_486 57 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 176 261 (Polychromatic418967fa.accept_23_10_15_8_1_15981 56 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 176 261 (accept_3_4 55 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 176 261 (Polychromatic418967fa.accept_12_6_8_9_1_553 54 176
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 176 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 53 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 176 261 (accept_3_4 52 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 176 261 (Polychromatic418967fa.accept_19_13_5_14_1_3530 51 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 176 261 (Polychromatic418967fa.accept_13_11_7_1_1_1386 50 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 176 261 (accept_3_4 49 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 176 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 48 176 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 176 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 47 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 176 261 (accept_3_4 46 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 176 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 45 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 176 261 (Polychromatic418967fa.accept_19_6_5_14_1_3582 44 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 176 261 (accept_3_4 43 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 176 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 42 176
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 176 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 41 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 176 261 (accept_3_4 40 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 176 261 (Polychromatic418967fa.accept_15_9_11_6_1_637 39 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 176 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 38 176 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 176 261 (accept_3_4 37 176 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 176 261 (Polychromatic418967fa.accept_19_17_5_14_1_3587 36 176 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 176 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 35 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 176 261 (accept_3_4 34 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 176 261 (Polychromatic418967fa.accept_15_3_11_6_1_3083 33 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 176 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 32 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 176 261 (accept_3_4 31 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 176 261 (Polychromatic418967fa.accept_12_6_8_9_1_553 30 176
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 176 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 29 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 176 261 (accept_3_4 28 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 176 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 27 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 176 261 (Polychromatic418967fa.accept_20_6_16_1_1_7262 26 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 176 261 (accept_3_4 25 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 176 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 24 176 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 176 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 23 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 176 261 (accept_3_4 22 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 176 261 (Polychromatic418967fa.accept_13_8_7_1_1_1385 21 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 176 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 20 176 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 176 261 (accept_3_4 19 176 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 176 261 (Polychromatic418967fa.accept_12_6_8_9_1_553 18 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 176 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 17 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 176 261 (accept_3_4 16 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 176 261 (Polychromatic418967fa.accept_10_5_6_1_1_836 15 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 176 261 (Polychromatic418967fa.accept_24_14_8_21_1_15908 14 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 176 261 (accept_3_4 13 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 176 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 12 176
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 176 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 11 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 176 261 (accept_3_4 10 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  176 261 (Polychromatic418967fa.accept_15_9_11_6_1_637 9 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 176 261 (Polychromatic418967fa.accept_13_8_7_1_1_1385 8 176 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 176 261 (accept_3_4 7 176 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 176 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 6 176 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 176 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 5 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 176 261 (accept_3_4 4 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  176 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 3 176 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 176 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 2 176 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 176 261 (accept_3_4 1 176 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 176
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 87 175 261
  (Eq.refl Bool.true) (allA_succ_of_accept 86 175 261 (accept_3_5 86 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 175 261 (Polychromatic418967fa.accept_13_7_6_1_1_368 85 175 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 175 261 (Polychromatic418967fa.accept_10_4_5_1_1_497 84 175
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 175 261 (accept_3_5 83 175
  261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 175 261 (Polychromatic418967fa.accept_4_2_3_1_1_2
  82 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 175 261
  (Polychromatic418967fa.accept_13_3_6_1_1_3797 81 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 175 261 (accept_3_5 80 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 175 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325 79 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 175 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 175 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 175 261 (accept_3_5 77 175 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 175 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 175 261
  (Polychromatic418967fa.accept_11_9_10_8_1_444 75 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 175 261 (accept_3_5 74 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 175 261 (Polychromatic418967fa.accept_13_8_6_1_1_3808 73 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 175 261 (Polychromatic418967fa.accept_13_7_6_1_1_368 72 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 175 261 (accept_3_5 71 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 175 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 175 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 175 261
  (Polychromatic418967fa.accept_10_9_5_1_1_1325 69 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 175 261 (accept_3_5 68 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 175 261 (Polychromatic418967fa.accept_13_2_6_1_1_3807 67 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 175 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 175 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 175 261 (accept_3_5 65 175 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 175 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 175 261
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 63 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 175 261 (accept_3_5 62 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 175 261 (Polychromatic418967fa.accept_13_9_6_1_1_2902 61 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 175 261 (Polychromatic418967fa.accept_13_8_6_1_1_3808 60 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 175 261 (accept_3_5 59 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 175 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 175 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 175 261
  (Polychromatic418967fa.accept_13_5_6_1_1_822 57 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 175 261 (accept_3_5 56 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 175 261 (Polychromatic418967fa.accept_13_3_6_1_1_3797 55 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 175 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 175 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 175 261 (accept_3_5 53 175 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 175 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 175 261
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 51 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 175 261 (accept_3_5 50 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 175 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325 49 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 175 261 (Polychromatic418967fa.accept_13_9_6_1_1_2902 48 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 175 261 (accept_3_5 47 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 175 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 175 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 175 261
  (Polychromatic418967fa.accept_17_11_5_6_1_4928 45 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 175 261 (accept_3_5 44 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 175 261 (Polychromatic418967fa.accept_27_16_13_18_1_8261 43 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 175 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 175 261 (accept_3_5 41 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 175 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 175 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 175 261
  (Polychromatic418967fa.accept_10_9_5_1_1_1325 39 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 175 261 (accept_3_5 38 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 175 261 (Polychromatic418967fa.accept_17_3_5_6_1_4826 37 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 175 261 (Polychromatic418967fa.accept_10_6_5_1_1_482 36 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 175 261 (accept_3_5 35 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 175 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 175 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 175 261
  (Polychromatic418967fa.accept_13_7_6_1_1_368 33 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 175 261 (accept_3_5 32 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 175 261 (Polychromatic418967fa.accept_11_9_10_8_1_444 31 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 175 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 175 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 175 261 (accept_3_5 29 175 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 175 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 175 261
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 27 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 175 261 (accept_3_5 26 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 175 261 (Polychromatic418967fa.accept_20_5_15_1_1_7278 25 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 175 261 (Polychromatic418967fa.accept_10_4_5_1_1_497 24 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 175 261 (accept_3_5 23 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 175 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 175 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 175 261
  (Polychromatic418967fa.accept_13_8_6_1_1_3808 21 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 175 261 (accept_3_5 20 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 175 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325 19 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 175 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 175 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 175 261 (accept_3_5 17 175 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 175 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 175 261
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 15 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 175 261 (accept_3_5 14 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 175 261 (Polychromatic418967fa.accept_19_13_4_14_1_11912 13 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 175 261 (Polychromatic418967fa.accept_14_12_7_9_1_726 12 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 175 261 (accept_3_5 11 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 175 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 175 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 175 261
  (Polychromatic418967fa.accept_10_9_5_1_1_1325 9 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 175 261 (accept_3_5 8 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  175 261 (Polychromatic418967fa.accept_13_7_6_1_1_368 7 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 175 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 175 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 175 261 (accept_3_5 5 175 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 175 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 175 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 175 261
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 3 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 175 261 (accept_3_5 2 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  175 261 (Polychromatic418967fa.accept_15_1_10_6_1_631 1 175 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 175 261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 88 174 261 (Eq.refl Bool.true) (allA_succ_of_gcd 87 174 261 87 1 2 3 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 174 261
  (Polychromatic418967fa.accept_12_2_6_9_1_19 86 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 174 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 85 174 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 174 261 3 28 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 174 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 83
  174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 174 261
  (Polychromatic418967fa.accept_12_10_6_9_1_549 82 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 174 261 3 27 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 174 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 80 174 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 174 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 79
  174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 174 261 3 26 58 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 174 261
  (Polychromatic418967fa.accept_10_7_4_1_1_1319 77 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 174 261 (Polychromatic418967fa.accept_11_10_9_8_1_1974 76 174 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 174 261 3 25 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 174 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 74
  174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 174 261
  (Polychromatic418967fa.accept_7_3_6_2_1_90 73 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 174 261 3 24 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 174 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 174 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 174 261 (Polychromatic418967fa.accept_12_10_6_9_1_549
  70 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 174 261 3 23 58 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 174 261
  (Polychromatic418967fa.accept_12_8_6_9_1_1608 68 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 174 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 174 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 174 261 3 22 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 174 261 (Polychromatic418967fa.accept_10_5_4_1_1_842
  65 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 174 261
  (Polychromatic418967fa.accept_7_1_6_2_1_18 64 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 174 261 3 21 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 174 261 (Polychromatic418967fa.accept_12_2_6_9_1_19 62 174 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 174 261 (Polychromatic418967fa.accept_13_9_5_1_1_1382
  61 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 174 261 3 20 58 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 174 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 174 261 29 2 6 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 57 174 261 3 19 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 174 261 (Polychromatic418967fa.accept_12_8_6_9_1_1608 56 174 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 174 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 55 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 174 261 3 18 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 174 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 53 174 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 174 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 52
  174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 174 261 3 17 58 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 174 261
  (Polychromatic418967fa.accept_7_1_6_2_1_18 50 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 174 261 (Polychromatic418967fa.accept_15_4_9_6_1_627 49 174 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 174 261 3 16 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 174 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 47
  174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 174 261
  (Polychromatic418967fa.accept_7_4_6_2_1_451 46 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 174 261 3 15 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 174 261 (Polychromatic418967fa.accept_12_8_6_9_1_1608 44 174 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 174 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 43 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 174 261 3 14 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 174 261 (Polychromatic418967fa.accept_15_11_9_6_1_1321 41 174 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 174 261
  (Polychromatic418967fa.accept_12_4_6_9_1_548 40 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 174 261 3 13 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 174 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 38 174 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 174 261 (Polychromatic418967fa.accept_10_7_4_1_1_1319
  37 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 174 261 3 12 58 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 174 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 174 261 (Polychromatic418967fa.accept_12_10_6_9_1_549 34 174 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 174 261 3 11 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 174 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 32
  174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 174 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 31 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 174 261 3 10 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 29 174 261 29 1 6 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 28 174 261 (Polychromatic418967fa.accept_12_4_6_9_1_548 28 174 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 174 261 3 9 58 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 174 261
  (Polychromatic418967fa.accept_12_2_6_9_1_19 26 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 174 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 25 174 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 174 261 3 8 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 174 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 23
  174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 174 261
  (Polychromatic418967fa.accept_7_1_6_2_1_18 22 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 174 261 3 7 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 174 261 (Polychromatic418967fa.accept_12_8_6_9_1_1608 20 174 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 174 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 174 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 174 261 3 6 58 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 174 261
  (Polychromatic418967fa.accept_7_3_6_2_1_90 17 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 174 261 (Polychromatic418967fa.accept_12_4_6_9_1_548 16 174 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 174 261 3 5 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 174 261 (Polychromatic418967fa.accept_12_2_6_9_1_19 14
  174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 174 261
  (Polychromatic418967fa.accept_20_13_14_1_1_5869 13 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 174 261 3 4 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 174 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 174 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 174 261
  (Polychromatic418967fa.accept_7_3_6_2_1_90 10 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 174 261 3 3 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 174 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 8 174 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 174 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 174 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 174 261 3 2 58 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 174 261
  (Polychromatic418967fa.accept_10_5_4_1_1_842 5 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 174 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 4 174 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 174 261 3 1 58 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 174 261 (Polychromatic418967fa.accept_12_2_6_9_1_19 2 174 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 174 261
  (Polychromatic418967fa.accept_7_1_6_2_1_18 1 174 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 174 261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  89 173 261 (Eq.refl Bool.true) (allA_succ_of_accept 88 173 261 (accept_3_4 88 173 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 173 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 87 173 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 173 261 (Polychromatic418967fa.accept_6_2_5_3_1_16 86
  173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 173 261 (accept_3_4 85
  173 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 173 261
  (Polychromatic418967fa.accept_18_12_11_9_1_4257 84 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 173 261 (Polychromatic418967fa.accept_13_5_4_1_1_364 83 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 173 261 (accept_3_4 82 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 173 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 81 173 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 173 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 80 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 173 261 (accept_3_4 79 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 173 261 (Polychromatic418967fa.accept_10_8_3_1_1_1316 78 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 173 261 (Polychromatic418967fa.accept_14_7_5_9_1_2911 77 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 173 261 (accept_3_4 76 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 173 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 75 173
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 173 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 74 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 173 261 (accept_3_4 73 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 173 261 (Polychromatic418967fa.accept_10_2_3_1_1_481 72 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 173 261 (Polychromatic418967fa.accept_24_23_5_21_1_5462 71 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 173 261 (accept_3_4 70 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 173 261 (Polychromatic418967fa.accept_17_1_3_6_1_3672 69 173
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 173 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 68 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 173 261 (accept_3_4 67 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 173 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 66 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 173 261 (Polychromatic418967fa.accept_16_1_13_5_1_2280 65 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 173 261 (accept_3_4 64 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 173 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 63 173
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 173 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 62 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 173 261 (accept_3_4 61 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 173 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 60 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 173 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 59 173 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 173 261 (accept_3_4 58 173 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 173 261 (Polychromatic418967fa.accept_13_5_4_1_1_364 57 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 173 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 56 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 173 261 (accept_3_4 55 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 173 261 (Polychromatic418967fa.accept_19_16_2_14_1_9221 54 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 173 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 53 173 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 173 261 (accept_3_4 52 173 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 173 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 51 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 173 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 50 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 173 261 (accept_3_4 49 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 173 261 (Polychromatic418967fa.accept_10_8_3_1_1_1316 48 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 173 261 (Polychromatic418967fa.accept_15_2_8_6_1_1340 47 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 173 261 (accept_3_4 46 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 173 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 45 173 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 173 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 173 261 (accept_3_4 43 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 173 261 (Polychromatic418967fa.accept_10_2_3_1_1_481 42 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 173 261 (Polychromatic418967fa.accept_16_9_13_5_1_2238 41 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 173 261 (accept_3_4 40 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 173 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 39 173 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 173 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 38 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 173 261 (accept_3_4 37 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 173 261 (Polychromatic418967fa.accept_13_10_4_1_1_2142 36 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 173 261 (Polychromatic418967fa.accept_14_7_5_9_1_2911 35 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 173 261 (accept_3_4 34 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 173 261 (Polychromatic418967fa.accept_16_1_13_5_1_2280 33 173
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 173 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 173 261 (accept_3_4 31 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 173 261 (Polychromatic418967fa.accept_18_12_11_9_1_4257 30 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 173 261 (Polychromatic418967fa.accept_13_3_4_1_1_363 29 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 173 261 (accept_3_4 28 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 173 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 27 173
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 173 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 26 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 173 261 (accept_3_4 25 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 173 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 24 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 173 261 (Polychromatic418967fa.accept_13_10_4_1_1_2142 23 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 173 261 (accept_3_4 22 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 173 261 (Polychromatic418967fa.accept_14_7_5_9_1_2911 21 173
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 173 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 173 261 (accept_3_4 19 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 173 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 18 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 173 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 17 173 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 173 261 (accept_3_4 16 173 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 173 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 15 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 173 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 14 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 173 261 (accept_3_4 13 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 173 261 (Polychromatic418967fa.accept_10_2_3_1_1_481 12 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 173 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 11 173 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 173 261 (accept_3_4 10 173 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 173 261 (Polychromatic418967fa.accept_16_9_13_5_1_2238 9 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 173 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 173 261 (accept_3_4 7 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  173 261 (Polychromatic418967fa.accept_23_6_12_8_1_15980 6 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 173 261 (Polychromatic418967fa.accept_13_5_4_1_1_364 5 173 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 173 261 (accept_3_4 4 173 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 173 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 3 173 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 173 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 2 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 173 261 (accept_3_4 1 173 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 173
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 90 172 261
  (Eq.refl Bool.true) (allA_succ_of_accept 89 172 261 (accept_3_5 89 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 172 261 (Polychromatic418967fa.accept_15_13_7_6_1_682 88 172 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 172 261 (Polychromatic418967fa.accept_15_12_7_6_1_4013 87 172
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 172 261 (accept_3_5 86 172
  261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 172 261
  (Polychromatic418967fa.accept_6_1_4_3_1_14 85 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 172 261 (Polychromatic418967fa.accept_13_6_3_1_1_1413 84 172 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 172 261 (accept_3_5 83 172 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 172 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 82 172 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 172 261 (Polychromatic418967fa.accept_8_1_4_5_1_48 81
  172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 172 261 (accept_3_5 80
  172 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 172 261
  (Polychromatic418967fa.accept_6_1_4_3_1_14 79 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 172 261 (Polychromatic418967fa.accept_12_6_4_9_1_544 78 172 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 172 261 (accept_3_5 77 172 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 172 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 76 172 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 172 261 (Polychromatic418967fa.accept_7_5_4_2_1_235
  75 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 172 261 (accept_3_5 74
  172 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 172 261
  (Polychromatic418967fa.accept_6_1_4_3_1_14 73 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 172 261 (Polychromatic418967fa.accept_13_7_3_1_1_814 72 172 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 172 261 (accept_3_5 71 172 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 172 261 (Polychromatic418967fa.accept_11_4_7_8_1_1926 70 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 172 261
  (Polychromatic418967fa.accept_7_6_4_2_1_236 69 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 172 261 (accept_3_5 68 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 172 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 172 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 66 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 172 261 (accept_3_5 65 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 172 261 (Polychromatic418967fa.accept_17_13_2_6_1_3683 64 172
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 172 261
  (Polychromatic418967fa.accept_10_3_2_1_1_839 63 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 172 261 (accept_3_5 62 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 172 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 172 261 (Polychromatic418967fa.accept_21_18_4_9_1_8484 60 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 172 261 (accept_3_5 59 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 172 261 (Polychromatic418967fa.accept_13_6_3_1_1_1413 58 172
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 172 261
  (Polychromatic418967fa.accept_8_1_4_5_1_48 57 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 172 261 (accept_3_5 56 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 172 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 172 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 54 172 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 172 261 (accept_3_5 53 172 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 172 261 (Polychromatic418967fa.accept_16_4_12_5_1_2287 52 172 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 172 261
  (Polychromatic418967fa.accept_18_15_10_9_1_2009 51 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 172 261 (accept_3_5 50 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 172 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 172 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 172 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 48 172 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 172 261 (accept_3_5 47 172 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 172 261 (Polychromatic418967fa.accept_10_6_2_1_1_494
  46 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 172 261
  (Polychromatic418967fa.accept_13_6_3_1_1_1413 45 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 172 261 (accept_3_5 44 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 172 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 172 261 (Polychromatic418967fa.accept_12_6_4_9_1_544 42 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 172 261 (accept_3_5 41 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 172 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 40 172 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 172 261
  (Polychromatic418967fa.accept_10_9_2_1_1_840 39 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 172 261 (accept_3_5 38 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 172 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 172 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 36 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 172 261 (accept_3_5 35 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 172 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 34 172 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 172 261
  (Polychromatic418967fa.accept_7_5_4_2_1_235 33 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 172 261 (accept_3_5 32 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 172 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 172 261 (Polychromatic418967fa.accept_12_6_4_9_1_544 30 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 172 261 (accept_3_5 29 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 172 261 (Polychromatic418967fa.accept_13_2_3_1_1_3823 28 172
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 172 261
  (Polychromatic418967fa.accept_7_6_4_2_1_236 27 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 172 261 (accept_3_5 26 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 172 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 172 261 (Polychromatic418967fa.accept_13_11_3_1_1_1397 24 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 172 261 (accept_3_5 23 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 172 261 (Polychromatic418967fa.accept_23_22_11_8_1_15979 22
  172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 172 261
  (Polychromatic418967fa.accept_17_4_2_6_1_2629 21 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 172 261 (accept_3_5 20 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 172 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 172 261 (Polychromatic418967fa.accept_12_6_4_9_1_544 18 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 172 261 (accept_3_5 17 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 172 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 16 172
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 172 261
  (Polychromatic418967fa.accept_11_4_7_8_1_1926 15 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 172 261 (accept_3_5 14 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 172 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 172 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 12 172 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 172 261 (accept_3_5 11 172 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 172 261 (Polychromatic418967fa.accept_16_10_12_5_1_2254 10 172 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 172 261
  (Polychromatic418967fa.accept_8_1_4_5_1_48 9 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 172 261 (accept_3_5 8 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  172 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 172 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 6 172 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 172 261 (accept_3_5 5 172 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 172 261 (Polychromatic418967fa.accept_11_4_7_8_1_1926 4 172 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 172 261
  (Polychromatic418967fa.accept_10_3_2_1_1_839 3 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 172 261 (accept_3_5 2 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  172 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 172 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 172
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 91 171 261
  (Eq.refl Bool.true) (allA_succ_of_gcd 90 171 261 9 10 19 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 171 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 89 171 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 171 261
  (Polychromatic418967fa.accept_16_8_11_5_1_3319 88 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 171 261 3 29 57 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 171 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 86 171 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 171 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 85
  171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 171 261 3 28 57 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 171 261
  (Polychromatic418967fa.accept_7_6_3_2_1_461 83 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 171 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 171 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 171 261 9 9 19 29 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 171 261 (Polychromatic418967fa.accept_11_3_6_8_1_1924
  80 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 171 261
  (Polychromatic418967fa.accept_12_7_3_9_1_999 79 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 171 261 3 26 57 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 171 261 (Polychromatic418967fa.accept_12_5_3_9_1_541 77 171 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 171 261 (Polychromatic418967fa.accept_7_6_3_2_1_461
  76 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 171 261 3 25 57 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 171 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 171 261 (Polychromatic418967fa.accept_12_1_3_9_1_174 73 171 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 171 261 9 8 19 29 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 171 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 71
  171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 171 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 70 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 171 261 3 23 57 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 171 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 68 171 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 171 261 (Polychromatic418967fa.accept_12_7_3_9_1_999
  67 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 171 261 3 22 57 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 171 261
  (Polychromatic418967fa.accept_12_5_3_9_1_541 65 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 171 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 64 171 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 171 261 9 7 19 29 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 171 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 62
  171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 171 261
  (Polychromatic418967fa.accept_7_5_3_2_1_249 61 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 171 261 3 20 57 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 171 261 (Polychromatic418967fa.accept_12_11_3_9_1_1630 59 171 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 171 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 58 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 171 261 3 19 57 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 171 261 (Polychromatic418967fa.accept_16_8_11_5_1_3319 56 171 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 171 261
  (Polychromatic418967fa.accept_7_6_3_2_1_461 55 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 171 261 9 6 19 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 171 261 (Polychromatic418967fa.accept_12_5_3_9_1_541 53 171 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 171 261 (Polychromatic418967fa.accept_20_12_11_1_1_3032 52 171
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 171 261 3 17 57 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 171 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 171 261 (Polychromatic418967fa.accept_12_1_3_9_1_174 49 171 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 171 261 3 16 57 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 171 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 47
  171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 171 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 46 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 171 261 9 5 19 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 171 261 (Polychromatic418967fa.accept_20_4_11_1_1_10409 44 171 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 171 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 43
  171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 171 261 3 14 57 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 171 261
  (Polychromatic418967fa.accept_7_6_3_2_1_461 41 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 171 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 40 171 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 171 261 3 13 57 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 171 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 38
  171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 171 261
  (Polychromatic418967fa.accept_12_1_3_9_1_174 37 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 171 261 9 4 19 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 171 261 (Polychromatic418967fa.accept_12_11_3_9_1_1630 35 171 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 171 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 171 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 171 261 3 11 57 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 171 261
  (Polychromatic418967fa.accept_13_6_2_1_1_2137 32 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 171 261 (Polychromatic418967fa.accept_12_7_3_9_1_999 31 171 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 171 261 3 10 57 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 171 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 29
  171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 171 261
  (Polychromatic418967fa.accept_20_8_11_1_1_7275 28 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 171 261 9 3 19 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 171 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 171 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 171 261 (Polychromatic418967fa.accept_11_3_6_8_1_1924 25 171
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 171 261 3 8 57 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 171 261
  (Polychromatic418967fa.accept_12_11_3_9_1_1630 23 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 171 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 171 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 171 261 3 7 57 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 171 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 20
  171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 171 261
  (Polychromatic418967fa.accept_7_5_3_2_1_249 19 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 171 261 9 2 19 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 171 261 (Polychromatic418967fa.accept_12_5_3_9_1_541 17 171 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 171 261 (Polychromatic418967fa.accept_13_3_2_1_1_2907 16 171
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 171 261 3 5 57 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 171 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 171 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 13 171 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 171 261 3 4 57 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 171 261 (Polychromatic418967fa.accept_12_11_3_9_1_1630
  11 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 171 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 10 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 171 261 9 1 19 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 171 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 8 171 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 171 261 (Polychromatic418967fa.accept_12_7_3_9_1_999 7 171 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 171 261 3 2 57 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 171 261
  (Polychromatic418967fa.accept_7_5_3_2_1_249 5 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 171 261 (Polychromatic418967fa.accept_20_4_11_1_1_10409 4 171 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 171 261 3 1 57 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 171 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 171 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 171 261
  (Polychromatic418967fa.accept_7_1_3_2_1_13 1 171 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 171 261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 92 170 261 (Eq.refl Bool.true) (allA_succ_of_accept 91 170 261 (accept_3_4 91 170 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 170 261 (Polychromatic418967fa.accept_11_2_5_8_1_470 90 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 170 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 89 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 170 261 (accept_3_4 88 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 170 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 170 261 (Polychromatic418967fa.accept_15_11_5_6_1_669 86 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 170 261 (accept_3_4 85 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 170 261 (Polychromatic418967fa.accept_20_4_10_1_1_13131 84 170
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 170 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 83 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 170 261 (accept_3_4 82 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 170 261 (Polychromatic418967fa.accept_14_11_2_9_1_5873 81 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 170 261 (Polychromatic418967fa.accept_11_3_5_8_1_458 80 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 170 261 (accept_3_4 79 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 170 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 78 170
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 170 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 77 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 170 261 (accept_3_4 76 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 170 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 170 261 (Polychromatic418967fa.accept_14_4_2_9_1_2092 74 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 170 261 (accept_3_4 73 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 170 261 (Polychromatic418967fa.accept_15_12_5_6_1_2148 72 170
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 170 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 71 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 170 261 (accept_3_4 70 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 170 261 (Polychromatic418967fa.accept_11_3_5_8_1_458 69 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 170 261 (Polychromatic418967fa.accept_11_2_5_8_1_470 68 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 170 261 (accept_3_4 67 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 170 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 66 170
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 170 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 65 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 170 261 (accept_3_4 64 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 170 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 170 261 (Polychromatic418967fa.accept_16_14_10_5_1_1393 62 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 170 261 (accept_3_4 61 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 170 261 (Polychromatic418967fa.accept_14_4_2_9_1_2092 60 170
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 170 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 170 261 (accept_3_4 58 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 170 261 (Polychromatic418967fa.accept_11_2_5_8_1_470 57 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 170 261 (Polychromatic418967fa.accept_15_11_5_6_1_669 56 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 170 261 (accept_3_4 55 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 170 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 54 170
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 170 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 53 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 170 261 (accept_3_4 52 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 170 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 170 261 (Polychromatic418967fa.accept_23_4_9_8_1_14231 50 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 170 261 (accept_3_4 49 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 170 261 (Polychromatic418967fa.accept_15_3_5_6_1_4005 48 170
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 170 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 170 261 (accept_3_4 46 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 170 261 (Polychromatic418967fa.accept_16_13_10_5_1_2278 45 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 170 261 (Polychromatic418967fa.accept_15_14_5_6_1_6168 44 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 170 261 (accept_3_4 43 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 170 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 42 170
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 170 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 41 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 170 261 (accept_3_4 40 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 170 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 170 261 (Polychromatic418967fa.accept_21_17_2_9_1_6867 38 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 170 261 (accept_3_4 37 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 170 261 (Polychromatic418967fa.accept_11_3_5_8_1_458 36 170
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 170 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 170 261 (accept_3_4 34 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 170 261 (Polychromatic418967fa.accept_15_3_5_6_1_4005 33 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 170 261 (Polychromatic418967fa.accept_14_4_2_9_1_2092 32 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 170 261 (accept_3_4 31 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 170 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 30 170
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 170 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 29 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 170 261 (accept_3_4 28 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 170 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 170 261 (Polychromatic418967fa.accept_15_11_5_6_1_669 26 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 170 261 (accept_3_4 25 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 170 261 (Polychromatic418967fa.accept_11_2_5_8_1_470 24 170
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 170 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 170 261 (accept_3_4 22 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 170 261 (Polychromatic418967fa.accept_14_7_2_9_1_2093 21 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 170 261 (Polychromatic418967fa.accept_19_1_18_14_1_6392 20 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 170 261 (accept_3_4 19 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 170 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 18 170
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 170 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 17 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 170 261 (accept_3_4 16 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 170 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 170 261 (Polychromatic418967fa.accept_11_3_5_8_1_458 14 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 170 261 (accept_3_4 13 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 170 261 (Polychromatic418967fa.accept_15_12_5_6_1_2148 12 170
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 170 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 11 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 170 261 (accept_3_4 10 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  170 261 (Polychromatic418967fa.accept_20_9_10_1_1_192 9 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 170 261 (Polychromatic418967fa.accept_22_8_16_19_1_9787 8 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 170 261 (accept_3_4 7 170 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 170 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 6 170 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 170 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 5 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 170 261 (accept_3_4 4 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  170 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 170 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 170 261 (Polychromatic418967fa.accept_11_2_5_8_1_470 2 170 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 170 261 (accept_3_4 1 170 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 170
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 93 169 261
  (Eq.refl Bool.true) (allA_succ_of_accept 92 169 261 (accept_3_5 92 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 169 261 (Polychromatic418967fa.accept_16_11_9_5_1_4412 91 169 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 169 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 90 169 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 169 261 (accept_3_5 89 169 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 169 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 88
  169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 169 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 87 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 169 261 (accept_3_5 86 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 169 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 85 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 169 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 84 169 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 169 261 (accept_3_5 83 169 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 169 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 82 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 169 261
  (Polychromatic418967fa.accept_16_1_9_5_1_5443 81 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 169 261 (accept_3_5 80 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 169 261 (Polychromatic418967fa.accept_19_3_17_14_1_2354 79 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 169 261 (Polychromatic418967fa.accept_10_8_9_1_1_189 78 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 169 261 (accept_3_5 77 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 169 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 169 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 169 261
  (Polychromatic418967fa.accept_10_5_9_1_1_187 75 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 169 261 (accept_3_5 74 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 169 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 73 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 169 261 (Polychromatic418967fa.accept_10_2_9_1_1_185 72 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 169 261 (accept_3_5 71 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 169 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 70 169 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 169 261
  (Polychromatic418967fa.accept_7_6_1_2_1_230 69 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 169 261 (accept_3_5 68 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 169 261 (Polychromatic418967fa.accept_11_1_4_8_1_1918 67 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 169 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 66 169 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 169 261 (accept_3_5 65 169 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 169 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 169 261
  (Polychromatic418967fa.accept_12_3_1_9_1_202 63 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 169 261 (accept_3_5 62 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 169 261 (Polychromatic418967fa.accept_16_13_9_5_1_3302 61 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 169 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 60 169 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 169 261 (accept_3_5 59 169 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 169 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 58 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 169 261
  (Polychromatic418967fa.accept_18_3_7_9_1_5486 57 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 169 261 (accept_3_5 56 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 169 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 55 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 169 261 (Polychromatic418967fa.accept_15_9_4_6_1_3075 54 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 169 261 (accept_3_5 53 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 169 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 169 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 169 261
  (Polychromatic418967fa.accept_11_7_4_8_1_1371 51 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 169 261 (accept_3_5 50 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 169 261 (Polychromatic418967fa.accept_16_1_9_5_1_5443 49 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 169 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 48 169 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 169 261 (accept_3_5 47 169 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 169 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 169 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 45 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 169 261 (accept_3_5 44 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 169 261 (Polychromatic418967fa.accept_15_13_4_6_1_3046 43 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 169 261 (Polychromatic418967fa.accept_10_2_9_1_1_185 42 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 169 261 (accept_3_5 41 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 169 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 169 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 169 261
  (Polychromatic418967fa.accept_12_3_1_9_1_202 39 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 169 261 (accept_3_5 38 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 169 261 (Polychromatic418967fa.accept_24_13_1_21_1_10818 37 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 169 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 36 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 169 261 (accept_3_5 35 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 169 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 169 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 169 261
  (Polychromatic418967fa.accept_16_1_9_5_1_5443 33 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 169 261 (accept_3_5 32 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 169 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 31 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 169 261 (Polychromatic418967fa.accept_16_14_9_5_1_4388 30 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 169 261 (accept_3_5 29 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 169 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 169 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 169 261
  (Polychromatic418967fa.accept_7_6_1_2_1_230 27 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 169 261 (accept_3_5 26 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 169 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 25 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 169 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 24 169 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 169 261 (accept_3_5 23 169 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 169 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 169 261
  (Polychromatic418967fa.accept_18_3_7_9_1_5486 21 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 169 261 (accept_3_5 20 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 169 261 (Polychromatic418967fa.accept_27_19_7_18_1_4284 19 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 169 261 (Polychromatic418967fa.accept_10_8_9_1_1_189 18 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 169 261 (accept_3_5 17 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 169 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 169 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 169 261
  (Polychromatic418967fa.accept_10_5_9_1_1_187 15 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 169 261 (accept_3_5 14 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 169 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 13 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 169 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 12 169 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 169 261 (accept_3_5 11 169 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 169 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 169 261
  (Polychromatic418967fa.accept_15_9_4_6_1_3075 9 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 169 261 (accept_3_5 8 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  169 261 (Polychromatic418967fa.accept_11_7_4_8_1_1371 7 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 169 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 6 169 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 169 261 (accept_3_5 5 169 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 169 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 169 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 169 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 3 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 169 261 (accept_3_5 2 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  169 261 (Polychromatic418967fa.accept_11_1_4_8_1_1918 1 169 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 169
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 94 168
  261 (Eq.refl Bool.true) (allA_succ_of_gcd 93 168 261 3 31 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 168 261 (Polychromatic418967fa.accept_16_12_8_5_1_3316 92 168
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 168 261
  (Polychromatic418967fa.accept_15_1_3_6_1_621 91 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 168 261 3 30 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 168 261 (Polychromatic418967fa.accept_10_9_8_1_1_1331 89 168 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 168 261
  (Polychromatic418967fa.accept_19_12_16_14_1_3661 88 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 87 168 261 3 29 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 86 168 261 (Polychromatic418967fa.accept_13_8_12_1_1_4662 86 168 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 168 261
  (Polychromatic418967fa.accept_15_10_3_6_1_3042 85 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 168 261 3 28 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 168 261 (Polychromatic418967fa.accept_10_3_8_1_1_182 83 168 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 168 261 (Polychromatic418967fa.accept_11_5_3_8_1_454
  82 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 168 261 3 27 56 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 168 261
  (Polychromatic418967fa.accept_13_2_12_1_1_343 80 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 168 261 (Polychromatic418967fa.accept_10_9_8_1_1_1331 79 168 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 168 261 3 26 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 168 261 (Polychromatic418967fa.accept_16_13_8_5_1_3298
  77 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 168 261
  (Polychromatic418967fa.accept_13_11_12_1_1_2154 76 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 75 168 261 3 25 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 74 168 261 (Polychromatic418967fa.accept_18_2_6_9_1_1032 74 168 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 168 261
  (Polychromatic418967fa.accept_10_3_8_1_1_182 73 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 168 261 3 24 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 168 261 (Polychromatic418967fa.accept_11_5_3_8_1_454 71 168 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 168 261
  (Polychromatic418967fa.accept_13_5_12_1_1_2123 70 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 168 261 3 23 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 168 261 (Polychromatic418967fa.accept_16_4_8_5_1_3317 68 168 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 168 261
  (Polychromatic418967fa.accept_13_2_12_1_1_343 67 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 168 261 3 22 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 168 261 (Polychromatic418967fa.accept_15_5_3_6_1_2128 65 168 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 168 261
  (Polychromatic418967fa.accept_27_10_6_18_1_15978 64 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 63 168 261 3 21 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 62 168 261 (Polychromatic418967fa.accept_18_8_6_9_1_5576 62 168 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 168 261
  (Polychromatic418967fa.accept_11_6_3_8_1_843 61 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 168 261 3 20 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 168 261 (Polychromatic418967fa.accept_10_9_8_1_1_1331 59 168 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 168 261
  (Polychromatic418967fa.accept_20_18_8_1_1_10382 58 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 57 168 261 3 19 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 56 168 261 (Polychromatic418967fa.accept_15_11_3_6_1_1306 56 168 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 168 261
  (Polychromatic418967fa.accept_15_10_3_6_1_3042 55 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 168 261 3 18 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 168 261 (Polychromatic418967fa.accept_10_3_8_1_1_182 53 168 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 168 261 (Polychromatic418967fa.accept_16_4_8_5_1_3317
  52 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 168 261 3 17 56 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 168 261
  (Polychromatic418967fa.accept_11_6_3_8_1_843 50 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 168 261 (Polychromatic418967fa.accept_10_9_8_1_1_1331 49 168 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 168 261 3 16 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 168 261 (Polychromatic418967fa.accept_13_8_12_1_1_4662
  47 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 168 261
  (Polychromatic418967fa.accept_15_1_3_6_1_621 46 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 168 261 3 15 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 168 261 (Polychromatic418967fa.accept_13_5_12_1_1_2123 44 168 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 168 261
  (Polychromatic418967fa.accept_10_3_8_1_1_182 43 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 168 261 3 14 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 168 261 (Polychromatic418967fa.accept_13_2_12_1_1_343 41 168 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 168 261
  (Polychromatic418967fa.accept_15_10_3_6_1_3042 40 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 168 261 3 13 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 168 261 (Polychromatic418967fa.accept_11_5_3_8_1_454 38 168 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 168 261
  (Polychromatic418967fa.accept_13_11_12_1_1_2154 37 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 36 168 261 3 12 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 35 168 261 (Polychromatic418967fa.accept_15_5_3_6_1_2128 35 168 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 168 261
  (Polychromatic418967fa.accept_13_8_12_1_1_4662 34 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 168 261 3 11 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 168 261 (Polychromatic418967fa.accept_18_14_6_9_1_1950 32 168 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 168 261
  (Polychromatic418967fa.accept_13_5_12_1_1_2123 31 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 168 261 3 10 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 168 261 (Polychromatic418967fa.accept_10_9_8_1_1_1331 29 168 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 168 261
  (Polychromatic418967fa.accept_11_6_3_8_1_843 28 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 168 261 3 9 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 168 261 (Polychromatic418967fa.accept_15_11_3_6_1_1306 26 168 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 168 261 (Polychromatic418967fa.accept_15_10_3_6_1_3042 25 168
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 168 261 3 8 56 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 168 261
  (Polychromatic418967fa.accept_10_3_8_1_1_182 23 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 168 261 (Polychromatic418967fa.accept_19_3_16_14_1_6369 22 168 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 168 261 3 7 56 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 168 261
  (Polychromatic418967fa.accept_15_5_3_6_1_2128 20 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 168 261 (Polychromatic418967fa.accept_10_9_8_1_1_1331 19 168 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 168 261 3 6 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 168 261 (Polychromatic418967fa.accept_11_6_3_8_1_843
  17 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 168 261
  (Polychromatic418967fa.accept_11_5_3_8_1_454 16 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 168 261 3 5 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 168 261 (Polychromatic418967fa.accept_17_14_15_6_1_4819 14 168 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 168 261 (Polychromatic418967fa.accept_10_3_8_1_1_182
  13 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 168 261 3 4 56 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 168 261
  (Polychromatic418967fa.accept_13_11_12_1_1_2154 11 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 168 261 (Polychromatic418967fa.accept_15_10_3_6_1_3042 10 168 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 168 261 3 3 56 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 168 261
  (Polychromatic418967fa.accept_13_8_12_1_1_4662 8 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 168 261 (Polychromatic418967fa.accept_18_7_6_9_1_4205 7 168 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 168 261 3 2 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 168 261 (Polychromatic418967fa.accept_11_5_3_8_1_454 5 168 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 168 261
  (Polychromatic418967fa.accept_16_4_8_5_1_3317 4 168 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 168 261 3 1 56 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 168 261 (Polychromatic418967fa.accept_13_2_12_1_1_343 2 168 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 168 261 (Polychromatic418967fa.accept_15_1_3_6_1_621 1 168 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 168
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 95 167
  261 (Eq.refl Bool.true) (allA_succ_of_accept 94 167 261 (accept_3_4 94 167 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 167 261 (Polychromatic418967fa.accept_11_5_2_8_1_866 93 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 167 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 92 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 167 261 (accept_3_4 91 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 167 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 167 261 (Polychromatic418967fa.accept_19_13_15_14_1_3549 89 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 167 261 (accept_3_4 88 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 167 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 87 167 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 167 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 86 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 167 261 (accept_3_4 85 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 167 261 (Polychromatic418967fa.accept_10_4_7_1_1_471 84 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 167 261 (Polychromatic418967fa.accept_15_8_2_6_1_2125 83 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 167 261 (accept_3_4 82 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 167 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 81 167 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 167 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 80 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 167 261 (accept_3_4 79 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 167 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 167 261 (Polychromatic418967fa.accept_13_12_11_1_1_2920 77 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 167 261 (accept_3_4 76 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 167 261 (Polychromatic418967fa.accept_12_3_11_9_1_193 75 167
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 167 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 167 261 (accept_3_4 73 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 167 261 (Polychromatic418967fa.accept_13_7_11_1_1_2903 72 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 167 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 71 167 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 167 261 (accept_3_4 70 167 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 167 261 (Polychromatic418967fa.accept_18_15_5_9_1_5529 69 167 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 167 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 68 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 167 261 (accept_3_4 67 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 167 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 167 261 (Polychromatic418967fa.accept_21_2_20_9_1_2507 65 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 167 261 (accept_3_4 64 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 167 261 (Polychromatic418967fa.accept_12_3_11_9_1_193 63 167
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 167 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 167 261 (accept_3_4 61 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 167 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 60 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 167 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 59 167 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 167 261 (accept_3_4 58 167 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 167 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 57 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 167 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 56 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 167 261 (accept_3_4 55 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 167 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 167 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 53 167 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 167 261 (accept_3_4 52 167 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 167 261 (Polychromatic418967fa.accept_12_3_11_9_1_193 51 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 167 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 167 261 (accept_3_4 49 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 167 261 (Polychromatic418967fa.accept_13_9_11_1_1_1375 48 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 167 261 (Polychromatic418967fa.accept_13_8_11_1_1_3789 47 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 167 261 (accept_3_4 46 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 167 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 45 167 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 167 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 167 261 (accept_3_4 43 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 167 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 167 261 (Polychromatic418967fa.accept_15_11_2_6_1_3010 41 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 167 261 (accept_3_4 40 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 167 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 39 167 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 167 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 167 261 (accept_3_4 37 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 167 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 36 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 167 261 (Polychromatic418967fa.accept_13_9_11_1_1_1375 35 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 167 261 (accept_3_4 34 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 167 261 (Polychromatic418967fa.accept_13_7_11_1_1_2903 33 167
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 167 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 167 261 (accept_3_4 31 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 167 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 167 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 29 167 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 167 261 (accept_3_4 28 167 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 167 261 (Polychromatic418967fa.accept_11_5_2_8_1_866 27 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 167 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 167 261 (accept_3_4 25 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 167 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 24 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 167 261 (Polychromatic418967fa.accept_13_10_11_1_1_2152 23 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 167 261 (accept_3_4 22 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 167 261 (Polychromatic418967fa.accept_13_8_11_1_1_3789 21 167
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 167 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 167 261 (accept_3_4 19 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 167 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 167 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 17 167 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 167 261 (accept_3_4 16 167 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 167 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 15 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 167 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 167 261 (accept_3_4 13 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 167 261 (Polychromatic418967fa.accept_13_12_11_1_1_2920 12 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 167 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 11 167 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 167 261 (accept_3_4 10 167 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 167 261 (Polychromatic418967fa.accept_13_9_11_1_1_1375 9 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 167 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 167 261 (accept_3_4 7 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  167 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 167 261 (Polychromatic418967fa.accept_11_5_2_8_1_866 5 167 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 167 261 (accept_3_4 4 167 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 167 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 3 167 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 167 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 167 261 (accept_3_4 1 167 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 167
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 96 166
  261 (Eq.refl Bool.true) (allA_succ_of_accept 95 166 261 (accept_3_5 95 166 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 94 166 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 94 166 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 166 261 (Polychromatic418967fa.accept_15_3_1_6_1_206
  93 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 166 261 (accept_3_5 92
  166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 166 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 91 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 90 166 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 90 166 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 166 261 (accept_3_5 89 166 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 166 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 88 166 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 166 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 87
  166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 166 261 (accept_3_5 86
  166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 166 261
  (Polychromatic418967fa.accept_6_1_4_3_1_14 85 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 166 261 (Polychromatic418967fa.accept_15_9_1_6_1_657 84 166 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 166 261 (accept_3_5 83 166 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 166 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 82 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 166 261
  (Polychromatic418967fa.accept_7_4_5_2_1_243 81 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 166 261 (accept_3_5 80 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 166 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 166 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 78 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 166 261 (accept_3_5 77 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 166 261 (Polychromatic418967fa.accept_13_11_10_1_1_1409 76 166
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 166 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 75 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 166 261 (accept_3_5 74 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 166 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 166 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 72 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 166 261 (accept_3_5 71 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 166 261 (Polychromatic418967fa.accept_11_4_1_8_1_1366 70 166
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 166 261
  (Polychromatic418967fa.accept_13_4_10_1_1_1390 69 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 166 261 (accept_3_5 68 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 166 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 166 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 66 166 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 166 261 (accept_3_5 65 166 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 166 261 (Polychromatic418967fa.accept_22_20_12_19_1_15977 64 166 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 166 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 166 261 (accept_3_5 62 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 166 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 166 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 60 166 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 166 261 (accept_3_5 59 166 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 166 261 (Polychromatic418967fa.accept_17_7_13_6_1_811 58 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 166 261
  (Polychromatic418967fa.accept_10_7_6_1_1_486 57 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 166 261 (accept_3_5 56 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 166 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 166 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 54 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 166 261 (accept_3_5 53 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 166 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 52 166 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 166 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 166 261 (accept_3_5 50 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 166 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 166 261 (Polychromatic418967fa.accept_11_4_1_8_1_1366 48 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 166 261 (accept_3_5 47 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 166 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 46 166 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 166 261
  (Polychromatic418967fa.accept_7_3_5_2_1_17 45 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 166 261 (accept_3_5 44 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 166 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 166 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 42 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 166 261 (accept_3_5 41 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 166 261 (Polychromatic418967fa.accept_15_10_1_6_1_3033 40 166
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 166 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 166 261 (accept_3_5 38 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 166 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 166 261 (Polychromatic418967fa.accept_16_4_6_5_1_2245 36 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 166 261 (accept_3_5 35 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 166 261 (Polychromatic418967fa.accept_20_14_6_1_1_3023 34 166
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 166 261
  (Polychromatic418967fa.accept_15_3_1_6_1_206 33 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 166 261 (accept_3_5 32 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 166 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 166 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 30 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 166 261 (accept_3_5 29 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 166 261 (Polychromatic418967fa.accept_17_11_13_6_1_2625 28 166
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 166 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 166 261 (accept_3_5 26 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 166 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 166 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 24 166 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 166 261 (accept_3_5 23 166 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 166 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 22 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 166 261
  (Polychromatic418967fa.accept_14_7_12_9_1_2926 21 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 166 261 (accept_3_5 20 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 166 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 166 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 18 166 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 166 261 (accept_3_5 17 166 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 166 261 (Polychromatic418967fa.accept_20_16_6_1_1_7270 16 166 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 166 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 166 261 (accept_3_5 14 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 166 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 166 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 12 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 166 261 (accept_3_5 11 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 166 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 10 166 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 166 261
  (Polychromatic418967fa.accept_13_9_10_1_1_1389 9 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 166 261 (accept_3_5 8 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  166 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 166 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 6 166 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 166 261 (accept_3_5 5 166 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 166 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 4 166 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 166 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 3 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 166 261 (accept_3_5 2 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  166 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 166 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 166
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 97 165
  261 (Eq.refl Bool.true) (allA_succ_of_gcd 96 165 261 3 32 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 165 261 (Polychromatic418967fa.accept_17_10_12_6_1_4917 95 165
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 165 261
  (Polychromatic418967fa.accept_10_4_5_1_1_497 94 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 93 165 261 3 31 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 92 165 261 (Polychromatic418967fa.accept_18_2_3_9_1_1996 92 165 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 165 261
  (Polychromatic418967fa.accept_18_1_3_9_1_328 91 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 165 261 3 30 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 165 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 89 165 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 165 261
  (Polychromatic418967fa.accept_13_10_9_1_1_5609 88 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 165 261 3 29 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 165 261 (Polychromatic418967fa.accept_10_6_5_1_1_482 86 165 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 165 261
  (Polychromatic418967fa.accept_18_13_3_9_1_4233 85 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 165 261 3 28 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 165 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 83 165 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 165 261 (Polychromatic418967fa.accept_7_5_4_2_1_235
  82 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 165 261 3 27 55 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 165 261
  (Polychromatic418967fa.accept_13_2_9_1_1_67 80 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 165 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325 79 165 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 165 261 3 26 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 165 261
  (Polychromatic418967fa.accept_19_1_13_14_1_3509 77 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 165 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 76 165 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 165 261 3 25 55 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 165 261
  (Polychromatic418967fa.accept_10_4_5_1_1_497 74 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 165 261 (Polychromatic418967fa.accept_13_8_9_1_1_2147 73 165 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 165 261 3 24 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 165 261 (Polychromatic418967fa.accept_13_6_9_1_1_5604
  71 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 165 261
  (Polychromatic418967fa.accept_13_5_9_1_1_1405 70 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 165 261 3 23 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 165 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 68 165 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 165 261 (Polychromatic418967fa.accept_13_2_9_1_1_67
  67 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 165 261 3 22 55 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 165 261
  (Polychromatic418967fa.accept_19_8_13_14_1_2373 65 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 165 261 (Polychromatic418967fa.accept_10_4_5_1_1_497 64 165 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 165 261 3 21 55 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 165 261
  (Polychromatic418967fa.accept_7_6_4_2_1_236 62 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 165 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 61 165 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 165 261 3 20 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 165 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325
  59 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 165 261
  (Polychromatic418967fa.accept_13_6_9_1_1_5604 58 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 165 261 3 19 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 165 261 (Polychromatic418967fa.accept_10_6_5_1_1_482 56 165 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 165 261 (Polychromatic418967fa.accept_7_6_4_2_1_236
  55 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 165 261 3 18 55 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 165 261
  (Polychromatic418967fa.accept_17_2_12_6_1_3737 53 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 165 261 (Polychromatic418967fa.accept_17_1_12_6_1_3735 52 165 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 165 261 3 17 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 165 261 (Polychromatic418967fa.accept_13_11_9_1_1_1407
  50 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 165 261
  (Polychromatic418967fa.accept_10_9_5_1_1_1325 49 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 165 261 3 16 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 165 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 47 165 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 165 261 (Polychromatic418967fa.accept_10_6_5_1_1_482
  46 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 165 261 3 15 55 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 165 261
  (Polychromatic418967fa.accept_10_4_5_1_1_497 44 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 165 261 (Polychromatic418967fa.accept_18_7_3_9_1_1020 43 165 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 165 261 3 14 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 165 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 41
  165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 165 261
  (Polychromatic418967fa.accept_7_5_4_2_1_235 40 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 165 261 3 13 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 165 261 (Polychromatic418967fa.accept_18_2_3_9_1_1996 38 165 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 165 261
  (Polychromatic418967fa.accept_13_11_9_1_1_1407 37 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 165 261 3 12 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 165 261 (Polychromatic418967fa.accept_17_1_12_6_1_3735 35 165 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 165 261
  (Polychromatic418967fa.accept_7_6_4_2_1_236 34 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 165 261 3 11 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 165 261 (Polychromatic418967fa.accept_13_6_9_1_1_5604 32 165 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 165 261
  (Polychromatic418967fa.accept_13_5_9_1_1_1405 31 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 165 261 3 10 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 165 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325 29 165 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 165 261
  (Polychromatic418967fa.accept_13_2_9_1_1_67 28 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 165 261 3 9 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 165 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 26 165 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 165 261 (Polychromatic418967fa.accept_18_7_3_9_1_1020 25 165
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 165 261 3 8 55 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 165 261
  (Polychromatic418967fa.accept_13_10_9_1_1_5609 23 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 165 261 (Polychromatic418967fa.accept_21_1_18_9_1_5290 22 165 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 165 261 3 7 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 165 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 20
  165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 165 261
  (Polychromatic418967fa.accept_7_5_4_2_1_235 19 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 165 261 3 6 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 165 261 (Polychromatic418967fa.accept_21_17_18_9_1_9968 17 165 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 165 261 (Polychromatic418967fa.accept_10_6_5_1_1_482
  16 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 165 261 3 5 55 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 165 261
  (Polychromatic418967fa.accept_10_4_5_1_1_497 14 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 165 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 13 165 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 165 261 3 4 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 165 261 (Polychromatic418967fa.accept_13_11_9_1_1_1407
  11 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 165 261
  (Polychromatic418967fa.accept_13_10_9_1_1_5609 10 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 165 261 3 3 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 165 261 (Polychromatic418967fa.accept_13_8_9_1_1_2147 8 165 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 165 261 (Polychromatic418967fa.accept_18_7_3_9_1_1020 7 165 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 165 261 3 2 55 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 165 261
  (Polychromatic418967fa.accept_7_5_4_2_1_235 5 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 165 261 (Polychromatic418967fa.accept_10_4_5_1_1_497 4 165 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 165 261 3 1 55 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 165 261 (Polychromatic418967fa.accept_13_2_9_1_1_67 2 165 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 165 261
  (Polychromatic418967fa.accept_17_1_12_6_1_3735 1 165 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 165 261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 98 164 261 (Eq.refl Bool.true) (allA_succ_of_accept 97 164 261 (accept_3_4 97 164 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 164 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 96 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 95 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 164 261 (accept_3_4 94 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 164 261 (Polychromatic418967fa.accept_18_3_2_9_1_1013 93 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 164 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 92 164 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 164 261 (accept_3_4 91 164 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 164 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 90 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 89 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 164 261 (accept_3_4 88 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 164 261 (Polychromatic418967fa.accept_10_7_4_1_1_1319 87 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 164 261 (Polychromatic418967fa.accept_11_9_10_8_1_444 86 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 164 261 (accept_3_4 85 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 164 261 (Polychromatic418967fa.accept_13_6_8_1_1_2913 84 164
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 83 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 164 261 (accept_3_4 82 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 164 261 (Polychromatic418967fa.accept_8_1_4_5_1_48 81 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 164 261 (Polychromatic418967fa.accept_15_5_14_6_1_5120 80 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 164 261 (accept_3_4 79 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 164 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 78 164 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 77 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 164 261 (accept_3_4 76 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 164 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 75 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 164 261 (Polychromatic418967fa.accept_13_9_8_1_1_824 74 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 164 261 (accept_3_4 73 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 164 261 (Polychromatic418967fa.accept_13_7_8_1_1_2145 72 164
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 71 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 164 261 (accept_3_4 70 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 164 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 69 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 164 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 68 164 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 164 261 (accept_3_4 67 164 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 164 261 (Polychromatic418967fa.accept_12_6_8_9_1_553 66 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 65 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 164 261 (accept_3_4 64 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 164 261 (Polychromatic418967fa.accept_13_11_8_1_1_3815 63 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 164 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 62 164 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 164 261 (accept_3_4 61 164 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 164 261 (Polychromatic418967fa.accept_16_12_4_5_1_2273 60 164 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 59 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 164 261 (accept_3_4 58 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 164 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 57 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 164 261 (Polychromatic418967fa.accept_16_8_4_5_1_4379 56 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 164 261 (accept_3_4 55 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 164 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 54 164 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 53 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 164 261 (accept_3_4 52 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 164 261 (Polychromatic418967fa.accept_13_12_8_1_1_825 51 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 164 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 50 164 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 164 261 (accept_3_4 49 164 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 164 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 48 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 47 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 164 261 (accept_3_4 46 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 164 261 (Polychromatic418967fa.accept_10_5_4_1_1_842 45 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 164 261 (Polychromatic418967fa.accept_13_5_8_1_1_2161 44 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 164 261 (accept_3_4 43 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 164 261 (Polychromatic418967fa.accept_11_9_10_8_1_444 42 164
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 41 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 164 261 (accept_3_4 40 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 164 261 (Polychromatic418967fa.accept_15_9_14_6_1_3004 39 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 164 261 (Polychromatic418967fa.accept_13_12_8_1_1_825 38 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 164 261 (accept_3_4 37 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 164 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 36 164 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 35 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 164 261 (accept_3_4 34 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 164 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 33 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 164 261 (Polychromatic418967fa.accept_13_6_8_1_1_2913 32 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 164 261 (accept_3_4 31 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 164 261 (Polychromatic418967fa.accept_12_6_8_9_1_553 30 164
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 29 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 164 261 (accept_3_4 28 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 164 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 27 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 164 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 26 164 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 164 261 (accept_3_4 25 164 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 164 261 (Polychromatic418967fa.accept_13_11_8_1_1_3815 24 164 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 23 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 164 261 (accept_3_4 22 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 164 261 (Polychromatic418967fa.accept_17_4_11_6_1_3730 21 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 164 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 20 164 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 164 261 (accept_3_4 19 164 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 164 261 (Polychromatic418967fa.accept_12_6_8_9_1_553 18 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 17 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 164 261 (accept_3_4 16 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 164 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 15 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 164 261 (Polychromatic418967fa.accept_21_14_17_9_1_5326 14 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 164 261 (accept_3_4 13 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 164 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 12 164 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 11 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 164 261 (accept_3_4 10 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  164 261 (Polychromatic418967fa.accept_8_1_4_5_1_48 9 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 164 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 8 164 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 164 261 (accept_3_4 7 164 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 164 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 6 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 164 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 5 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 164 261 (accept_3_4 4 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  164 261 (Polychromatic418967fa.accept_18_3_2_9_1_1013 3 164 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 164 261 (Polychromatic418967fa.accept_19_2_12_14_1_11919 2 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 164 261 (accept_3_4 1 164 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 164
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 99
  163 261 (Eq.refl Bool.true) (allA_succ_of_accept 98 163 261 (accept_3_5 98 163 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 97 163 261 (Polychromatic418967fa.accept_13_6_7_1_1_335 97 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 163 261
  (Polychromatic418967fa.accept_18_6_1_9_1_5551 96 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 163 261 (accept_3_5 95 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 163 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 163 261 (Polychromatic418967fa.accept_18_3_1_9_1_1929 93 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 163 261 (accept_3_5 92 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 163 261 (Polychromatic418967fa.accept_19_15_11_14_1_11940 91
  163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 163 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 90 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 163 261 (accept_3_5 89 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 163 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 88 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 163 261 (Polychromatic418967fa.accept_11_10_9_8_1_1974 87 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 163 261 (accept_3_5 86 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 163 261 (Polychromatic418967fa.accept_19_9_11_14_1_10626 85
  163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 163 261
  (Polychromatic418967fa.accept_13_6_7_1_1_335 84 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 163 261 (accept_3_5 83 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 163 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 163 261 (Polychromatic418967fa.accept_13_3_7_1_1_334 81 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 163 261 (accept_3_5 80 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 163 261 (Polychromatic418967fa.accept_15_4_13_6_1_642 79 163
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 163 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 78 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 163 261 (accept_3_5 77 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 163 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 163 261 (Polychromatic418967fa.accept_12_3_7_9_1_1009 75 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 163 261 (accept_3_5 74 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 163 261 (Polychromatic418967fa.accept_13_8_7_1_1_1385 73 163
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 163 261
  (Polychromatic418967fa.accept_10_2_3_1_1_481 72 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 163 261 (accept_3_5 71 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 163 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 163 261 (Polychromatic418967fa.accept_21_6_16_9_1_5300 69 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 163 261 (accept_3_5 68 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 163 261 (Polychromatic418967fa.accept_15_7_13_6_1_696 67 163
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 163 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 66 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 163 261 (accept_3_5 65 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 163 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 163 261 (Polychromatic418967fa.accept_12_3_7_9_1_1009 63 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 163 261 (accept_3_5 62 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 163 261 (Polychromatic418967fa.accept_23_15_2_8_1_15976 61 163
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 163 261
  (Polychromatic418967fa.accept_13_8_7_1_1_1385 60 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 163 261 (accept_3_5 59 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 163 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 163 261 (Polychromatic418967fa.accept_18_3_1_9_1_1929 57 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 163 261 (accept_3_5 56 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 163 261 (Polychromatic418967fa.accept_13_3_7_1_1_334 55 163
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 163 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 54 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 163 261 (accept_3_5 53 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 163 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 163 261 (Polychromatic418967fa.accept_12_3_7_9_1_1009 51 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 163 261 (accept_3_5 50 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 163 261 (Polychromatic418967fa.accept_15_4_13_6_1_642 49 163
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 163 261
  (Polychromatic418967fa.accept_10_8_3_1_1_1316 48 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 163 261 (accept_3_5 47 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 163 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 163 261 (Polychromatic418967fa.accept_13_6_7_1_1_335 45 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 163 261 (accept_3_5 44 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 163 261 (Polychromatic418967fa.accept_11_10_9_8_1_1974 43 163
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 163 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 42 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 163 261 (accept_3_5 41 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 163 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 163 261 (Polychromatic418967fa.accept_12_3_7_9_1_1009 39 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 163 261 (accept_3_5 38 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 163 261 (Polychromatic418967fa.accept_13_11_7_1_1_1386 37 163
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 163 261
  (Polychromatic418967fa.accept_19_17_11_14_1_7858 36 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 163 261 (accept_3_5 35 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 163 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 163 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 163 261 (Polychromatic418967fa.accept_17_16_10_6_1_7313 33 163
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 163 261 (accept_3_5 32 163
  261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 163 261
  (Polychromatic418967fa.accept_21_10_16_9_1_5302 31 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 163 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 163 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 163 261 (accept_3_5 29 163 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 163 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 163 261
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 27 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 163 261 (accept_3_5 26 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 163 261 (Polychromatic418967fa.accept_19_6_11_14_1_10624 25 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 163 261 (Polychromatic418967fa.accept_13_11_7_1_1_1386 24 163 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 163 261 (accept_3_5 23 163 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 163 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 22
  163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 163 261
  (Polychromatic418967fa.accept_11_10_9_8_1_1974 21 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 163 261 (accept_3_5 20 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 163 261 (Polychromatic418967fa.accept_13_6_7_1_1_335 19 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 163 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 163 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 163 261 (accept_3_5 17 163 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 163 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 163 261
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 15 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 163 261 (accept_3_5 14 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 163 261 (Polychromatic418967fa.accept_20_13_3_1_1_3065 13 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 163 261 (Polychromatic418967fa.accept_10_2_3_1_1_481 12 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 163 261 (accept_3_5 11 163 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 163 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 163 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 163 261
  (Polychromatic418967fa.accept_19_9_11_14_1_10626 9 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 163 261 (accept_3_5 8 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 163 261 (Polychromatic418967fa.accept_15_7_13_6_1_696 7 163 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 163 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 163 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 163 261 (accept_3_5 5 163 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 163 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 4
  163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 163 261
  (Polychromatic418967fa.accept_12_3_7_9_1_1009 3 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 163 261 (accept_3_5 2 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  163 261 (Polychromatic418967fa.accept_23_1_2_8_1_15975 1 163 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 163
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 100
  162 261 (Eq.refl Bool.true) (allA_succ_of_gcd 99 162 261 9 11 18 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 162 261 (Polychromatic418967fa.accept_12_2_6_9_1_19 98 162 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 162 261
  (Polychromatic418967fa.accept_7_6_1_2_1_230 97 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 162 261 3 32 54 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 162 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 95 162 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 162 261 (Polychromatic418967fa.accept_7_3_1_2_1_247
  94 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 162 261 3 31 54 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 162 261
  (Polychromatic418967fa.accept_12_8_6_9_1_1608 92 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 162 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 91 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 162 261 9 10 18 29 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 162 261 (Polychromatic418967fa.accept_10_9_2_1_1_840
  89 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 162 261
  (Polychromatic418967fa.accept_12_4_6_9_1_548 88 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 162 261 3 29 54 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 162 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 86 162 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 162 261 (Polychromatic418967fa.accept_13_7_6_1_1_368
  85 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 162 261 3 28 54 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 162 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 83 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 162 261 (Polychromatic418967fa.accept_12_10_6_9_1_549 82 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 162 261 9 9 18 29 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 162 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 80
  162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 162 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 79 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 162 261 3 26 54 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 162 261 (Polychromatic418967fa.accept_15_2_12_6_1_3063 77 162 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 162 261
  (Polychromatic418967fa.accept_7_6_1_2_1_230 76 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 162 261 3 25 54 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 162 261 (Polychromatic418967fa.accept_12_2_6_9_1_19 74 162 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 162 261 (Polychromatic418967fa.accept_7_3_1_2_1_247
  73 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 162 261 9 8 18 29
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 162 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 71 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 162 261 (Polychromatic418967fa.accept_12_10_6_9_1_549 70 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 162 261 3 23 54 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 162 261 (Polychromatic418967fa.accept_12_8_6_9_1_1608
  68 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 162 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 67 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 162 261 3 22 54 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 162 261 (Polychromatic418967fa.accept_15_5_12_6_1_639 65 162 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 162 261
  (Polychromatic418967fa.accept_12_4_6_9_1_548 64 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 162 261 9 7 18 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 162 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 62 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 162 261 (Polychromatic418967fa.accept_13_9_6_1_1_2902 61 162
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 162 261 3 20 54 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 162 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 162 261 (Polychromatic418967fa.accept_12_10_6_9_1_549 58 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 162 261 3 19 54 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 162 261 (Polychromatic418967fa.accept_10_6_2_1_1_494
  56 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 162 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 55 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 162 261 9 6 18 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 162 261 (Polychromatic418967fa.accept_10_3_2_1_1_839 53 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 162 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 52 162 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 162 261 3 17 54 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 162 261
  (Polychromatic418967fa.accept_12_2_6_9_1_19 50 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 162 261 (Polychromatic418967fa.accept_10_9_2_1_1_840 49 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 162 261 3 16 54 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 162 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 47
  162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 162 261
  (Polychromatic418967fa.accept_10_6_2_1_1_494 46 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 162 261 9 5 18 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 162 261 (Polychromatic418967fa.accept_12_8_6_9_1_1608 44 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 162 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 162 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 162 261 3 14 54 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 162 261
  (Polychromatic418967fa.accept_7_6_1_2_1_230 41 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 162 261 (Polychromatic418967fa.accept_12_4_6_9_1_548 40 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 162 261 3 13 54 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 162 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 38
  162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 162 261
  (Polychromatic418967fa.accept_15_7_12_6_1_1327 37 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 162 261 9 4 18 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 162 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 162 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 34 162 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 162 261 3 11 54 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 162 261
  (Polychromatic418967fa.accept_12_8_6_9_1_1608 32 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 162 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 162 261 3 10 54 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 162 261 (Polychromatic418967fa.accept_10_9_2_1_1_840
  29 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 162 261
  (Polychromatic418967fa.accept_12_4_6_9_1_548 28 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 162 261 9 3 18 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 162 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 26 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 162 261 (Polychromatic418967fa.accept_15_10_12_6_1_3000 25 162
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 162 261 3 8 54 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 162 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 162 261 (Polychromatic418967fa.accept_12_10_6_9_1_549 22 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 162 261 3 7 54 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 162 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 20
  162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 162 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 19 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 162 261 9 2 18 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 162 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 17 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 162 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 16 162
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 162 261 3 5 54 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 162 261
  (Polychromatic418967fa.accept_12_2_6_9_1_19 14 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 162 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 13 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 162 261 3 4 54 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 162 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 11
  162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 162 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 10 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 162 261 9 1 18 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 162 261 (Polychromatic418967fa.accept_12_8_6_9_1_1608 8 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 162 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 162 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 162 261 3 2 54 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 162 261
  (Polychromatic418967fa.accept_13_5_6_1_1_822 5 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 162 261 (Polychromatic418967fa.accept_12_4_6_9_1_548 4 162 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 162 261 3 1 54 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 162 261 (Polychromatic418967fa.accept_12_2_6_9_1_19 2 162 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 162 261
  (Polychromatic418967fa.accept_14_1_8_9_1_1312 1 162 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 162 261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 101 161 261 (Eq.refl Bool.true) (allA_succ_of_accept 100 161 261 (accept_3_4 100 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 161 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 99 161
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 98 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 161 261 (accept_3_4 97 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 161 261 (Polychromatic418967fa.accept_14_12_7_9_1_726 96 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 161 261 (Polychromatic418967fa.accept_13_4_5_1_1_833 95 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 161 261 (accept_3_4 94 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 161 261 (Polychromatic418967fa.accept_15_3_11_6_1_3083 93 161
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 92 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 161 261 (accept_3_4 91 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 161 261 (Polychromatic418967fa.accept_13_12_5_1_1_1383 90 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 161 261 (Polychromatic418967fa.accept_14_5_7_9_1_3828 89 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 161 261 (accept_3_4 88 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 161 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 87 161
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 86 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 161 261 (accept_3_4 85 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 161 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 84 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 161 261 (Polychromatic418967fa.accept_17_15_8_6_1_8733 83 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 161 261 (accept_3_4 82 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 161 261 (Polychromatic418967fa.accept_11_4_7_8_1_1926 81 161
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 80 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 161 261 (accept_3_4 79 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 161 261 (Polychromatic418967fa.accept_15_3_11_6_1_3083 78 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 161 261 (Polychromatic418967fa.accept_13_12_5_1_1_1383 77 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 161 261 (accept_3_4 76 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 161 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 75 161
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 74 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 161 261 (accept_3_4 73 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 161 261 (Polychromatic418967fa.accept_14_2_7_9_1_2937 72 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 161 261 (Polychromatic418967fa.accept_13_6_5_1_1_834 71 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 161 261 (accept_3_4 70 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 161 261 (Polychromatic418967fa.accept_13_4_5_1_1_833 69 161
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 68 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 161 261 (accept_3_4 67 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 161 261 (Polychromatic418967fa.accept_17_15_8_6_1_8733 66 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 161 261 (Polychromatic418967fa.accept_15_5_11_6_1_692 65 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 161 261 (accept_3_4 64 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 161 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 63 161
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 62 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 161 261 (accept_3_4 61 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 161 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 60 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 161 261 (Polychromatic418967fa.accept_11_4_7_8_1_1926 59 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 161 261 (accept_3_4 58 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 161 261 (Polychromatic418967fa.accept_16_9_1_5_1_2282 57 161
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 56 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 161 261 (accept_3_4 55 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 161 261 (Polychromatic418967fa.accept_14_12_7_9_1_726 54 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 161 261 (Polychromatic418967fa.accept_24_5_17_21_1_15974 53 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 161 261 (accept_3_4 52 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 161 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 51 161
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 50 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 161 261 (accept_3_4 49 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 161 261 (Polychromatic418967fa.accept_11_4_7_8_1_1926 48 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 161 261 (Polychromatic418967fa.accept_13_8_5_1_1_1381 47 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 161 261 (accept_3_4 46 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 161 261 (Polychromatic418967fa.accept_13_6_5_1_1_834 45 161
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 161 261 (accept_3_4 43 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 161 261 (Polychromatic418967fa.accept_13_3_5_1_1_2144 42 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 161 261 (Polychromatic418967fa.accept_16_9_1_5_1_2282 41 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 161 261 (accept_3_4 40 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 161 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 39 161
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 38 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 161 261 (accept_3_4 37 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 161 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 36 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 161 261 (Polychromatic418967fa.accept_13_9_5_1_1_1382 35 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 161 261 (accept_3_4 34 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 161 261 (Polychromatic418967fa.accept_14_5_7_9_1_3828 33 161
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 161 261 (accept_3_4 31 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 161 261 (Polychromatic418967fa.accept_13_4_5_1_1_833 30 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 161 261 (Polychromatic418967fa.accept_13_3_5_1_1_2144 29 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 161 261 (accept_3_4 28 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 161 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 27 161
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 26 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 161 261 (accept_3_4 25 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 161 261 (Polychromatic418967fa.accept_15_9_11_6_1_637 24 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 161 261 (Polychromatic418967fa.accept_19_4_9_14_1_1345 23 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 161 261 (accept_3_4 22 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 161 261 (Polychromatic418967fa.accept_13_8_5_1_1_1381 21 161
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 161 261 (accept_3_4 19 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 161 261 (Polychromatic418967fa.accept_15_3_11_6_1_3083 18 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 161 261 (Polychromatic418967fa.accept_13_4_5_1_1_833 17 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 161 261 (accept_3_4 16 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 161 261 (Polychromatic418967fa.accept_11_4_7_8_1_1926 15 161
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 14 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 161 261 (accept_3_4 13 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 161 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 12 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 161 261 (Polychromatic418967fa.accept_19_11_9_14_1_6386 11 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 161 261 (accept_3_4 10 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 161 261 (Polychromatic418967fa.accept_13_9_5_1_1_1382 9 161 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 161 261 (accept_3_4 7 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  161 261 (Polychromatic418967fa.accept_13_6_5_1_1_834 6 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 161 261 (Polychromatic418967fa.accept_14_5_7_9_1_3828 5 161 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 161 261 (accept_3_4 4 161 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 161 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 3 161 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 161 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 2 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 161 261 (accept_3_4 1 161 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 161
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  102 160 261 (Eq.refl Bool.true) (allA_succ_of_accept 101 160 261 (accept_3_5 101 160 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 160 261 (Polychromatic418967fa.accept_19_5_8_14_1_6384 100 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 160 261
  (Polychromatic418967fa.accept_7_1_6_2_1_18 99 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 160 261 (accept_3_5 98 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 97 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 160 261 (Polychromatic418967fa.accept_13_5_4_1_1_364 96 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 160 261 (accept_3_5 95 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 160 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 94 160 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 160 261
  (Polychromatic418967fa.accept_15_3_10_6_1_632 93 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 160 261 (accept_3_5 92 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 91 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 160 261 (Polychromatic418967fa.accept_12_6_4_9_1_544 90 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 160 261 (accept_3_5 89 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 160 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 88 160 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 160 261
  (Polychromatic418967fa.accept_7_3_6_2_1_90 87 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 160 261 (accept_3_5 86 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 85 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 160 261 (Polychromatic418967fa.accept_17_16_7_6_1_7343 84 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 160 261 (accept_3_5 83 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 160 261 (Polychromatic418967fa.accept_17_14_7_6_1_11222 82 160
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 160 261
  (Polychromatic418967fa.accept_7_4_6_2_1_451 81 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 160 261 (accept_3_5 80 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 79 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 160 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 78 160 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 160 261 (accept_3_5 77 160 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 160 261 (Polychromatic418967fa.accept_15_1_10_6_1_631 76 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 160 261
  (Polychromatic418967fa.accept_13_10_4_1_1_2142 75 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 160 261 (accept_3_5 74 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 160 261 (Polychromatic418967fa.accept_15_12_10_6_1_2134 72 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 160 261 (accept_3_5 71 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 160 261 (Polychromatic418967fa.accept_13_5_4_1_1_364 70 160
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 160 261
  (Polychromatic418967fa.accept_11_3_6_8_1_1924 69 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 160 261 (accept_3_5 68 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 160 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 66 160 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 160 261 (accept_3_5 65 160 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 160 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 64 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 160 261
  (Polychromatic418967fa.accept_15_3_10_6_1_632 63 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 160 261 (accept_3_5 62 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 160 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 60 160 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 160 261 (accept_3_5 59 160 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 160 261 (Polychromatic418967fa.accept_11_3_6_8_1_1924 58 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 160 261
  (Polychromatic418967fa.accept_7_1_6_2_1_18 57 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 160 261 (accept_3_5 56 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 160 261 (Polychromatic418967fa.accept_12_6_4_9_1_544 54 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 160 261 (accept_3_5 53 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 160 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 52 160 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 160 261
  (Polychromatic418967fa.accept_18_15_16_9_1_4299 51 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 160 261 (accept_3_5 50 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 160 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 160 261 (Polychromatic418967fa.accept_15_3_10_6_1_632 48 160
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 160 261 (accept_3_5 47 160
  261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 160 261
  (Polychromatic418967fa.accept_7_4_6_2_1_451 46 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 160 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 45 160 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 160 261 (accept_3_5 44 160 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 160 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 160 261 (Polychromatic418967fa.accept_12_6_4_9_1_544
  42 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 160 261 (accept_3_5 41
  160 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 160 261
  (Polychromatic418967fa.accept_19_2_8_14_1_3648 40 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 160 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 39 160 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 160 261 (accept_3_5 38 160 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 160 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 160 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 36
  160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 160 261 (accept_3_5 35
  160 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 160 261
  (Polychromatic418967fa.accept_15_4_10_6_1_2997 34 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 160 261 (Polychromatic418967fa.accept_15_3_10_6_1_632 33 160 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 160 261 (accept_3_5 32 160 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 160 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 160 261 (Polychromatic418967fa.accept_12_6_4_9_1_544
  30 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 160 261 (accept_3_5 29
  160 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 160 261
  (Polychromatic418967fa.accept_19_9_8_14_1_10621 28 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 160 261 (Polychromatic418967fa.accept_15_12_10_6_1_2134 27 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 160 261 (accept_3_5 26 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 160 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 160 261
  (Polychromatic418967fa.accept_7_3_6_2_1_90 24 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 160 261 (accept_3_5 23 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 160 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 22 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 160 261 (Polychromatic418967fa.accept_19_2_8_14_1_3648 21 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 160 261 (accept_3_5 20 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 160 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 160 261
  (Polychromatic418967fa.accept_7_4_6_2_1_451 18 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 160 261 (accept_3_5 17 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 160 261 (Polychromatic418967fa.accept_13_3_4_1_1_363 16 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 160 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 15 160 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 160 261 (accept_3_5 14 160 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 160 261
  (Polychromatic418967fa.accept_15_12_10_6_1_2134 12 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 160 261 (accept_3_5 11 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 160 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 10 160 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 160 261 (Polychromatic418967fa.accept_19_9_8_14_1_10621 9 160
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 160 261 (accept_3_5 8 160 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 7
  160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 160 261
  (Polychromatic418967fa.accept_12_6_4_9_1_544 6 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 160 261 (accept_3_5 5 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  160 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 4 160 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 160 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 3 160 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 160 261 (accept_3_5 2 160 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 160 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 160 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 160
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  103 159 261 (Eq.refl Bool.true) (allA_succ_of_gcd 102 159 261 3 34 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 159 261 (Polychromatic418967fa.accept_7_3_5_2_1_17
  101 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 159 261
  (Polychromatic418967fa.accept_16_4_15_5_1_5537 100 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 99 159 261 3 33 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 98 159 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 98 159 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 159 261
  (Polychromatic418967fa.accept_12_1_3_9_1_174 97 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 159 261 3 32 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 159 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 95 159 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 159 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 94
  159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 159 261 3 31 53 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 159 261
  (Polychromatic418967fa.accept_10_2_9_1_1_185 92 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 159 261 (Polychromatic418967fa.accept_11_3_5_8_1_458 91 159 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 159 261 3 30 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 159 261 (Polychromatic418967fa.accept_12_5_3_9_1_541
  89 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 159 261
  (Polychromatic418967fa.accept_7_4_5_2_1_243 88 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 159 261 3 29 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 159 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 86 159 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 159 261 (Polychromatic418967fa.accept_10_5_9_1_1_187
  85 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 159 261 3 28 53 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 159 261
  (Polychromatic418967fa.accept_12_11_3_9_1_1630 83 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 159 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 159 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 159 261 3 27 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 159 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 80
  159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 159 261
  (Polychromatic418967fa.accept_11_2_5_8_1_470 79 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 159 261 3 26 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 159 261 (Polychromatic418967fa.accept_12_5_3_9_1_541 77 159 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 159 261
  (Polychromatic418967fa.accept_13_11_3_1_1_1397 76 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 159 261 3 25 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 159 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 74 159 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 159 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 73
  159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 159 261 3 24 53 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 159 261
  (Polychromatic418967fa.accept_12_11_3_9_1_1630 71 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 159 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 159 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 159 261 3 23 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 159 261 (Polychromatic418967fa.accept_10_8_9_1_1_189
  68 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 159 261
  (Polychromatic418967fa.accept_7_4_5_2_1_243 67 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 159 261 3 22 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 159 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 65 159 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 159 261 (Polychromatic418967fa.accept_15_4_9_6_1_627
  64 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 159 261 3 21 53 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 159 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 159 261 (Polychromatic418967fa.accept_12_1_3_9_1_174 61 159 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 159 261 3 20 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 159 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 59
  159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 159 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 58 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 159 261 3 19 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 159 261 (Polychromatic418967fa.accept_13_4_3_1_1_2898 56 159 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 159 261
  (Polychromatic418967fa.accept_10_5_9_1_1_187 55 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 159 261 3 18 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 159 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 53 159 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 159 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 52
  159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 159 261 3 17 53 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 159 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 159 261 (Polychromatic418967fa.accept_12_1_3_9_1_174 49 159 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 159 261 3 16 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 159 261 (Polychromatic418967fa.accept_11_3_5_8_1_458
  47 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 159 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 46 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 159 261 3 15 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 159 261 (Polychromatic418967fa.accept_13_5_3_1_1_1398 44 159 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 159 261
  (Polychromatic418967fa.accept_12_7_3_9_1_999 43 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 159 261 3 14 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 159 261 (Polychromatic418967fa.accept_12_5_3_9_1_541 41 159 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 159 261
  (Polychromatic418967fa.accept_18_4_15_9_1_6882 40 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 159 261 3 13 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 159 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 159 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 159 261 (Polychromatic418967fa.accept_12_1_3_9_1_174
  37 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 159 261 3 12 53 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 159 261
  (Polychromatic418967fa.accept_10_5_9_1_1_187 35 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 159 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 159 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 159 261 3 11 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 159 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 32
  159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 159 261
  (Polychromatic418967fa.accept_7_3_5_2_1_17 31 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 159 261 3 10 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 159 261 (Polychromatic418967fa.accept_12_5_3_9_1_541 29 159 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 159 261 (Polychromatic418967fa.accept_10_8_9_1_1_189
  28 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 159 261 3 9 53 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 159 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 159 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 25 159 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 159 261 3 8 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 159 261 (Polychromatic418967fa.accept_12_11_3_9_1_1630
  23 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 159 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 22 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 159 261 3 7 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 159 261 (Polychromatic418967fa.accept_13_7_3_1_1_814 20 159 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 159 261 (Polychromatic418967fa.accept_12_7_3_9_1_999 19 159
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 159 261 3 6 53 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 159 261
  (Polychromatic418967fa.accept_7_3_5_2_1_17 17 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 159 261 (Polychromatic418967fa.accept_15_1_9_6_1_1323 16 159 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 159 261 3 5 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 159 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 14
  159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 159 261
  (Polychromatic418967fa.accept_11_2_5_8_1_470 13 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 159 261 3 4 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 159 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 11 159 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 159 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 159 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 159 261 3 3 53 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 159 261
  (Polychromatic418967fa.accept_10_8_9_1_1_189 8 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 159 261 (Polychromatic418967fa.accept_12_7_3_9_1_999 7 159 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 159 261 3 2 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 159 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 5 159 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 159 261
  (Polychromatic418967fa.accept_7_4_5_2_1_243 4 159 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 159 261 3 1 53 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 159 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 159 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 159 261 (Polychromatic418967fa.accept_12_1_3_9_1_174 1 159 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 159
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  104 158 261 (Eq.refl Bool.true) (allA_succ_of_accept 103 158 261 (accept_3_4 103 158 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 158 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 102 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 158 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 101 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 158 261 (accept_3_4 100 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 158 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 158 261 (Polychromatic418967fa.accept_27_17_23_18_1_6238 98 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 158 261 (accept_3_4 97 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 158 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 96 158 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 158 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 95 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 158 261 (accept_3_4 94 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 158 261 (Polychromatic418967fa.accept_10_3_8_1_1_182 93 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 158 261 (Polychromatic418967fa.accept_15_2_8_6_1_1340 92 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 158 261 (accept_3_4 91 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 158 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 90 158 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 158 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 89 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 158 261 (accept_3_4 88 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 158 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 158 261 (Polychromatic418967fa.accept_14_2_4_9_1_2121 86 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 158 261 (accept_3_4 85 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 158 261 (Polychromatic418967fa.accept_11_7_4_8_1_1371 84 158
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 158 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 83 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 158 261 (accept_3_4 82 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 158 261 (Polychromatic418967fa.accept_13_3_2_1_1_2907 81 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 158 261 (Polychromatic418967fa.accept_23_11_20_8_1_15973 80 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 158 261 (accept_3_4 79 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 158 261 (Polychromatic418967fa.accept_11_1_4_8_1_1918 78 158
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 158 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 77 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 158 261 (accept_3_4 76 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 158 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 158 261 (Polychromatic418967fa.accept_13_9_2_1_1_813 74 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 158 261 (accept_3_4 73 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 158 261 (Polychromatic418967fa.accept_14_2_4_9_1_2121 72 158
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 158 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 71 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 158 261 (accept_3_4 70 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 158 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 69 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 158 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 68 158 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 158 261 (accept_3_4 67 158 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 158 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 66 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 158 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 65 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 158 261 (accept_3_4 64 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 158 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 158 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 62 158 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 158 261 (accept_3_4 61 158 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 158 261 (Polychromatic418967fa.accept_18_6_14_9_1_3039 60 158 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 158 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 158 261 (accept_3_4 58 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 158 261 (Polychromatic418967fa.accept_16_9_14_5_1_2239 57 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 158 261 (Polychromatic418967fa.accept_11_1_4_8_1_1918 56 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 158 261 (accept_3_4 55 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 158 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 54 158 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 158 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 53 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 158 261 (accept_3_4 52 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 158 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 158 261 (Polychromatic418967fa.accept_19_12_6_14_1_15972 50 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 158 261 (accept_3_4 49 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 158 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 48 158 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 158 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 158 261 (accept_3_4 46 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 158 261 (Polychromatic418967fa.accept_11_1_4_8_1_1918 45 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 158 261 (Polychromatic418967fa.accept_14_2_4_9_1_2121 44 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 158 261 (accept_3_4 43 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 158 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 42 158
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 158 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 41 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 158 261 (accept_3_4 40 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 158 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 158 261 (Polychromatic418967fa.accept_13_12_2_1_1_2909 38 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 158 261 (accept_3_4 37 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 158 261 (Polychromatic418967fa.accept_20_16_18_1_1_8836 36 158
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 158 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 158 261 (accept_3_4 34 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 158 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 33 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 158 261 (Polychromatic418967fa.accept_13_6_2_1_1_2137 32 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 158 261 (accept_3_4 31 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 158 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 30 158
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 158 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 29 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 158 261 (accept_3_4 28 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 158 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 158 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 26 158 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 158 261 (accept_3_4 25 158 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 158 261 (Polychromatic418967fa.accept_18_6_14_9_1_3039 24 158 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 158 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 158 261 (accept_3_4 22 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 158 261 (Polychromatic418967fa.accept_17_4_5_6_1_8717 21 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 158 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 20 158 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 158 261 (accept_3_4 19 158 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 158 261 (Polychromatic418967fa.accept_11_7_4_8_1_1371 18 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 158 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 17 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 158 261 (accept_3_4 16 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 158 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 158 261 (Polychromatic418967fa.accept_15_14_8_6_1_2133 14 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 158 261 (accept_3_4 13 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 158 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 12 158 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 158 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 11 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 158 261 (accept_3_4 10 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  158 261 (Polychromatic418967fa.accept_10_9_8_1_1_1331 9 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 158 261 (Polychromatic418967fa.accept_19_8_6_14_1_5009 8 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 158 261 (accept_3_4 7 158 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 158 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 6 158 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 158 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 5 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 158 261 (accept_3_4 4 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  158 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 158 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 158 261 (Polychromatic418967fa.accept_14_2_4_9_1_2121 2 158 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 158 261 (accept_3_4 1 158 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 158
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 105 157 261 (Eq.refl Bool.true) (allA_succ_of_accept 104 157 261 (accept_3_5 104 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 157 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 103 157
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 157 261
  (Polychromatic418967fa.accept_15_12_7_6_1_4013 102 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 157 261 (accept_3_5 101 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 100 157 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 157 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 99 157 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 157 261 (accept_3_5 98 157 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 157 261 (Polychromatic418967fa.accept_7_6_3_2_1_461
  97 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 157 261
  (Polychromatic418967fa.accept_7_5_3_2_1_249 96 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 157 261 (accept_3_5 95 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 94 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 157 261 (Polychromatic418967fa.accept_11_5_3_8_1_454 93 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 157 261 (accept_3_5 92 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 157 261 (Polychromatic418967fa.accept_15_1_7_6_1_6127 91 157
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 157 261
  (Polychromatic418967fa.accept_7_6_3_2_1_461 90 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 157 261 (accept_3_5 89 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 88 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 157 261 (Polychromatic418967fa.accept_12_3_1_9_1_202 87 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 157 261 (accept_3_5 86 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 157 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 85 157 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 157 261
  (Polychromatic418967fa.accept_10_4_7_1_1_471 84 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 157 261 (accept_3_5 83 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 82 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 157 261 (Polychromatic418967fa.accept_16_1_13_5_1_2280 81 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 157 261 (accept_3_5 80 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 157 261 (Polychromatic418967fa.accept_17_11_4_6_1_2631 79 157
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 157 261
  (Polychromatic418967fa.accept_7_1_3_2_1_13 78 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 157 261 (accept_3_5 77 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 157 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 75 157 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 157 261 (accept_3_5 74 157 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 157 261 (Polychromatic418967fa.accept_15_13_7_6_1_682 73 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 157 261
  (Polychromatic418967fa.accept_11_6_3_8_1_843 72 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 157 261 (accept_3_5 71 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 70 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 157 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 69 157 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 157 261 (accept_3_5 68 157 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 157 261 (Polychromatic418967fa.accept_19_10_5_14_1_3583 67 157 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 157 261
  (Polychromatic418967fa.accept_10_6_7_1_1_1297 66 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 157 261 (accept_3_5 65 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 157 261 (Polychromatic418967fa.accept_12_3_1_9_1_202 63 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 157 261 (accept_3_5 62 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 157 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 61 157 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 157 261
  (Polychromatic418967fa.accept_11_5_3_8_1_454 60 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 157 261 (accept_3_5 59 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 58 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 157 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 57 157 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 157 261 (accept_3_5 56 157 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 157 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 55 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 157 261
  (Polychromatic418967fa.accept_7_5_3_2_1_249 54 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 157 261 (accept_3_5 53 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 157 261 (Polychromatic418967fa.accept_12_3_1_9_1_202 51 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 157 261 (accept_3_5 50 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 157 261 (Polychromatic418967fa.accept_11_5_3_8_1_454 49 157
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 157 261
  (Polychromatic418967fa.accept_7_6_3_2_1_461 48 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 157 261 (accept_3_5 47 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 157 261 (Polychromatic418967fa.accept_17_11_4_6_1_2631 45 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 157 261 (accept_3_5 44 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 157 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 43 157 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 157 261
  (Polychromatic418967fa.accept_15_12_7_6_1_4013 42 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 157 261 (accept_3_5 41 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 157 261 (Polychromatic418967fa.accept_11_6_3_8_1_843 39 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 157 261 (accept_3_5 38 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 157 261 (Polychromatic418967fa.accept_21_16_10_9_1_9965 37 157
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 157 261
  (Polychromatic418967fa.accept_7_1_3_2_1_13 36 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 157 261 (accept_3_5 35 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 157 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 33 157 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 157 261 (accept_3_5 32 157 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 157 261 (Polychromatic418967fa.accept_15_1_7_6_1_6127 31 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 157 261
  (Polychromatic418967fa.accept_19_11_5_14_1_6351 30 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 157 261 (accept_3_5 29 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 157 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 157 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 27 157 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 157 261 (accept_3_5 26 157 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 157 261
  (Polychromatic418967fa.accept_16_9_13_5_1_2238 25 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 157 261 (Polychromatic418967fa.accept_10_4_7_1_1_471 24 157 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 157 261 (accept_3_5 23 157 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 157 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 157 261
  (Polychromatic418967fa.accept_18_3_13_9_1_4260 21 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 157 261 (accept_3_5 20 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 157 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 19 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 157 261 (Polychromatic418967fa.accept_16_2_13_5_1_2257 18 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 157 261 (accept_3_5 17 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 157 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 157 261
  (Polychromatic418967fa.accept_7_1_3_2_1_13 15 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 157 261 (accept_3_5 14 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 157 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 13 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 157 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 12 157 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 157 261 (accept_3_5 11 157 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 157 261
  (Polychromatic418967fa.accept_16_9_13_5_1_2238 9 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 157 261 (accept_3_5 8 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  157 261 (Polychromatic418967fa.accept_21_7_10_9_1_6848 7 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 157 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 6 157 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 157 261 (accept_3_5 5 157 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 157 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 157 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 157 261
  (Polychromatic418967fa.accept_12_3_1_9_1_202 3 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 157 261 (accept_3_5 2 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  157 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 1 157 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 157
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 106 156 261 (Eq.refl Bool.true) (allA_succ_of_gcd 105 156 261 3 35 52 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 104 156 261
  (Polychromatic418967fa.accept_11_5_2_8_1_866 104 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 156 261 (Polychromatic418967fa.accept_16_7_12_5_1_734 103 156 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 156 261 3 34 52 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 156 261
  (Polychromatic418967fa.accept_18_11_12_9_1_992 101 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 156 261 (Polychromatic418967fa.accept_16_4_12_5_1_2287 100 156 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 99 156 261 3 33 52 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 156 261
  (Polychromatic418967fa.accept_20_18_16_1_1_8850 98 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 97 156 261 (Polychromatic418967fa.accept_8_1_4_5_1_48 97 156 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 156 261 3 32 52 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 156 261
  (Polychromatic418967fa.accept_10_5_6_1_1_836 95 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 156 261 (Polychromatic418967fa.accept_17_9_3_6_1_11232 94 156 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 156 261 3 31 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 156 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296
  92 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 156 261
  (Polychromatic418967fa.accept_14_7_2_9_1_2093 91 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 156 261 3 30 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 156 261 (Polychromatic418967fa.accept_8_1_4_5_1_48 89 156 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 156 261 (Polychromatic418967fa.accept_14_4_2_9_1_2092
  88 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 156 261 3 29 52 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 156 261
  (Polychromatic418967fa.accept_17_1_3_6_1_3672 86 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 156 261 (Polychromatic418967fa.accept_10_5_6_1_1_836 85 156 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 156 261 3 28 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 156 261 (Polychromatic418967fa.accept_18_11_12_9_1_992
  83 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 156 261
  (Polychromatic418967fa.accept_10_2_6_1_1_1296 82 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 156 261 3 27 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 156 261 (Polychromatic418967fa.accept_22_14_2_19_1_12906 80 156 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 156 261
  (Polychromatic418967fa.accept_22_13_2_19_1_12904 79 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 78 156 261 3 26 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 77 156 261 (Polychromatic418967fa.accept_10_7_6_1_1_486 77 156 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 156 261
  (Polychromatic418967fa.accept_18_4_12_9_1_2011 76 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 156 261 3 25 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 156 261 (Polychromatic418967fa.accept_14_4_2_9_1_2092 74 156 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 156 261
  (Polychromatic418967fa.accept_8_1_4_5_1_48 73 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 156 261 3 24 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 156 261 (Polychromatic418967fa.accept_11_5_2_8_1_866 71 156 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 156 261
  (Polychromatic418967fa.accept_18_16_12_9_1_5504 70 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 69 156 261 3 23 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 68 156 261 (Polychromatic418967fa.accept_16_4_12_5_1_2287 68 156 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 156 261
  (Polychromatic418967fa.accept_10_7_6_1_1_486 67 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 156 261 3 22 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 156 261 (Polychromatic418967fa.accept_8_1_4_5_1_48 65 156 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 156 261
  (Polychromatic418967fa.accept_18_10_12_9_1_2012 64 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 63 156 261 3 21 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 62 156 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 62 156 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 156 261
  (Polychromatic418967fa.accept_22_17_2_19_1_14261 61 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 60 156 261 3 20 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 59 156 261 (Polychromatic418967fa.accept_18_5_12_9_1_6871 59 156 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 156 261
  (Polychromatic418967fa.accept_16_10_12_5_1_2254 58 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 57 156 261 3 19 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 56 156 261 (Polychromatic418967fa.accept_16_8_12_5_1_200 56 156 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 156 261
  (Polychromatic418967fa.accept_10_5_6_1_1_836 55 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 156 261 3 18 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 156 261 (Polychromatic418967fa.accept_14_11_2_9_1_5873 53 156 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 156 261
  (Polychromatic418967fa.accept_10_2_6_1_1_1296 52 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 156 261 3 17 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 156 261 (Polychromatic418967fa.accept_22_6_2_19_1_8143 50 156 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 156 261
  (Polychromatic418967fa.accept_8_1_4_5_1_48 49 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 156 261 3 16 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 156 261 (Polychromatic418967fa.accept_10_7_6_1_1_486 47 156 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 156 261 (Polychromatic418967fa.accept_14_4_2_9_1_2092
  46 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 156 261 3 15 52 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 156 261
  (Polychromatic418967fa.accept_25_19_6_11_1_15971 44 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 156 261 (Polychromatic418967fa.accept_17_9_3_6_1_11232 43 156 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 156 261 3 14 52 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 156 261
  (Polychromatic418967fa.accept_8_1_4_5_1_48 41 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 156 261 (Polychromatic418967fa.accept_16_8_12_5_1_200 40 156 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 156 261 3 13 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 156 261 (Polychromatic418967fa.accept_11_5_2_8_1_866
  38 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 156 261
  (Polychromatic418967fa.accept_10_7_6_1_1_486 37 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 156 261 3 12 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 156 261 (Polychromatic418967fa.accept_10_5_6_1_1_836 35 156 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 156 261
  (Polychromatic418967fa.accept_18_16_12_9_1_5504 34 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 33 156 261 3 11 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 32 156 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 32 156 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 156 261
  (Polychromatic418967fa.accept_17_14_3_6_1_3716 31 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 156 261 3 10 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 156 261 (Polychromatic418967fa.accept_18_11_12_9_1_992 29 156 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 156 261
  (Polychromatic418967fa.accept_18_10_12_9_1_2012 28 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 27 156 261 3 9 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 26 156 261 (Polychromatic418967fa.accept_16_10_12_5_1_2254 26 156 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 156 261
  (Polychromatic418967fa.accept_8_1_4_5_1_48 25 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 156 261 3 8 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 156 261 (Polychromatic418967fa.accept_16_7_12_5_1_734 23 156 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 156 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 22 156
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 156 261 3 7 52 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 156 261
  (Polychromatic418967fa.accept_16_4_12_5_1_2287 20 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 156 261 (Polychromatic418967fa.accept_24_19_12_21_1_15970 19 156 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 156 261 3 6 52 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 156 261
  (Polychromatic418967fa.accept_8_1_4_5_1_48 17 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 156 261 (Polychromatic418967fa.accept_11_5_2_8_1_866 16 156 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 156 261 3 5 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 156 261 (Polychromatic418967fa.accept_17_14_3_6_1_3716
  14 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 156 261
  (Polychromatic418967fa.accept_19_13_4_14_1_11912 13 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 156 261 3 4 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 156 261 (Polychromatic418967fa.accept_14_11_2_9_1_5873 11 156 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 156 261
  (Polychromatic418967fa.accept_16_10_12_5_1_2254 10 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 9 156 261 3 3 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 8 156 261 (Polychromatic418967fa.accept_16_8_12_5_1_200 8 156 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 156 261 (Polychromatic418967fa.accept_10_7_6_1_1_486 7
  156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 156 261 3 2 52 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 156 261
  (Polychromatic418967fa.accept_10_5_6_1_1_836 5 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 156 261 (Polychromatic418967fa.accept_14_4_2_9_1_2092 4 156 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 156 261 3 1 52 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 156 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 2 156 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 156 261
  (Polychromatic418967fa.accept_8_1_4_5_1_48 1 156 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 156
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 107 155 261 (Eq.refl Bool.true) (allA_succ_of_accept 106 155 261 (accept_3_4 106 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 155 261 (Polychromatic418967fa.accept_16_9_11_5_1_2279 105
  155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 155 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 104 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 155 261 (accept_3_4 103 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 155 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 155 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 101 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 155 261 (accept_3_4 100 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 155 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325 99 155
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 155 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 98 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 155 261 (accept_3_4 97 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 155 261 (Polychromatic418967fa.accept_10_6_5_1_1_482 96 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 155 261 (Polychromatic418967fa.accept_23_3_17_8_1_15969 95 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 155 261 (accept_3_4 94 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 155 261 (Polychromatic418967fa.accept_13_2_12_1_1_343 93 155
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 155 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 92 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 155 261 (accept_3_4 91 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 155 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 155 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325 89 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 155 261 (accept_3_4 88 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 155 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 87 155 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 155 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 86 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 155 261 (accept_3_4 85 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 155 261 (Polychromatic418967fa.accept_10_4_5_1_1_497 84 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 155 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 83 155 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 155 261 (accept_3_4 82 155 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 155 261 (Polychromatic418967fa.accept_11_4_1_8_1_1366 81 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 155 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 80 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 155 261 (accept_3_4 79 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 155 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 155 261 (Polychromatic418967fa.accept_22_11_1_19_1_14315 77 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 155 261 (accept_3_4 76 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 155 261 (Polychromatic418967fa.accept_12_3_11_9_1_193 75 155
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 155 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 155 261 (accept_3_4 73 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 155 261 (Polychromatic418967fa.accept_15_12_5_6_1_2148 72 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 155 261 (Polychromatic418967fa.accept_15_11_5_6_1_669 71 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 155 261 (accept_3_4 70 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 155 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 69 155 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 155 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 68 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 155 261 (accept_3_4 67 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 155 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 155 261 (Polychromatic418967fa.accept_19_8_3_14_1_3571 65 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 155 261 (accept_3_4 64 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 155 261 (Polychromatic418967fa.accept_12_3_11_9_1_193 63 155
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 155 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 155 261 (accept_3_4 61 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 155 261 (Polychromatic418967fa.accept_13_8_12_1_1_4662 60 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 155 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 59 155 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 155 261 (accept_3_4 58 155 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 155 261 (Polychromatic418967fa.accept_13_5_12_1_1_2123 57 155 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 155 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 56 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 155 261 (accept_3_4 55 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 155 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 155 261 (Polychromatic418967fa.accept_33_20_23_30_1_15968 53 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 155 261 (accept_3_4 52 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 155 261 (Polychromatic418967fa.accept_12_3_11_9_1_193 51 155
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 155 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 155 261 (accept_3_4 49 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 155 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 48 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 155 261 (Polychromatic418967fa.accept_13_8_12_1_1_4662 47 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 155 261 (accept_3_4 46 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 155 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 45 155 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 155 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 155 261 (accept_3_4 43 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 155 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 155 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 41 155 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 155 261 (accept_3_4 40 155 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 155 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325 39 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 155 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 155 261 (accept_3_4 37 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 155 261 (Polychromatic418967fa.accept_10_6_5_1_1_482 36 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 155 261 (Polychromatic418967fa.accept_17_1_2_6_1_818 35 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 155 261 (accept_3_4 34 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 155 261 (Polychromatic418967fa.accept_15_3_5_6_1_4005 33 155
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 155 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 155 261 (accept_3_4 31 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 155 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 155 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325 29 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 155 261 (accept_3_4 28 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 155 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 27 155 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 155 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 155 261 (accept_3_4 25 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 155 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 24 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 155 261 (Polychromatic418967fa.accept_16_7_11_5_1_4402 23 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 155 261 (accept_3_4 22 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 155 261 (Polychromatic418967fa.accept_13_8_12_1_1_4662 21 155
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 155 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 155 261 (accept_3_4 19 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 155 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 155 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 17 155 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 155 261 (accept_3_4 16 155 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 155 261 (Polychromatic418967fa.accept_11_4_1_8_1_1366 15 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 155 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 155 261 (accept_3_4 13 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 155 261 (Polychromatic418967fa.accept_15_12_5_6_1_2148 12 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 155 261 (Polychromatic418967fa.accept_13_11_12_1_1_2154 11 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 155 261 (accept_3_4 10 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 155 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325 9 155 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 155 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 155 261 (accept_3_4 7 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  155 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 155 261 (Polychromatic418967fa.accept_13_5_12_1_1_2123 5 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 155 261 (accept_3_4 4 155 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 155 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 3 155 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 155 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 155 261 (accept_3_4 1 155 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 155
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 108 154 261 (Eq.refl Bool.true) (allA_succ_of_accept 107 154 261 (accept_3_5 107 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 154 261 (Polychromatic418967fa.accept_20_6_14_1_1_8896 106
  154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 154 261
  (Polychromatic418967fa.accept_10_5_4_1_1_842 105 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 154 261 (accept_3_5 104 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 154 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 103 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 154 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 102 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 154 261 (accept_3_5 101 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 154 261 (Polychromatic418967fa.accept_13_9_11_1_1_1375 100
  154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 154 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 99 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 154 261 (accept_3_5 98 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 154 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 97 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 154 261 (Polychromatic418967fa.accept_19_1_2_14_1_3666 96 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 154 261 (accept_3_5 95 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 154 261 (Polychromatic418967fa.accept_13_3_11_1_1_2122 94 154
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 154 261
  (Polychromatic418967fa.accept_16_13_10_5_1_2278 93 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 154 261 (accept_3_5 92 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 154 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 91 154 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 154 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 90 154
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 154 261 (accept_3_5 89 154
  261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 154 261
  (Polychromatic418967fa.accept_13_10_11_1_1_2152 88 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 154 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 154 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 154 261 (accept_3_5 86 154 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 154 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 85 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 154 261
  (Polychromatic418967fa.accept_15_9_4_6_1_3075 84 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 154 261 (accept_3_5 83 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 154 261 (Polychromatic418967fa.accept_21_19_7_9_1_11487 82 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 154 261 (Polychromatic418967fa.accept_13_3_11_1_1_2122 81 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 154 261 (accept_3_5 80 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 154 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 154 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 154 261
  (Polychromatic418967fa.accept_12_6_10_9_1_531 78 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 154 261 (accept_3_5 77 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 154 261 (Polychromatic418967fa.accept_16_12_10_5_1_5457 76 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 154 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 154 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 154 261 (accept_3_5 74 154 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 154 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 154 261
  (Polychromatic418967fa.accept_13_7_11_1_1_2903 72 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 154 261 (accept_3_5 71 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 154 261 (Polychromatic418967fa.accept_15_10_4_6_1_2129 70 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 154 261 (Polychromatic418967fa.accept_15_9_4_6_1_3075 69 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 154 261 (accept_3_5 68 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 154 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 154 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 154 261
  (Polychromatic418967fa.accept_12_6_10_9_1_531 66 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 154 261 (accept_3_5 65 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 154 261 (Polychromatic418967fa.accept_13_12_11_1_1_2920 64 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 154 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 154 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 154 261 (accept_3_5 62 154 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 154 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 154 261
  (Polychromatic418967fa.accept_13_8_11_1_1_3789 60 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 154 261 (accept_3_5 59 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 154 261 (Polychromatic418967fa.accept_15_13_4_6_1_3046 58 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 154 261 (Polychromatic418967fa.accept_10_7_4_1_1_1319 57 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 154 261 (accept_3_5 56 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 154 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 154 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 154 261
  (Polychromatic418967fa.accept_12_6_10_9_1_531 54 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 154 261 (accept_3_5 53 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 154 261 (Polychromatic418967fa.accept_21_10_7_9_1_11527 52 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 154 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 154 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 154 261 (accept_3_5 50 154 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 154 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 154 261
  (Polychromatic418967fa.accept_13_9_11_1_1_1375 48 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 154 261 (accept_3_5 47 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 154 261 (Polychromatic418967fa.accept_13_7_11_1_1_2903 46 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 154 261 (Polychromatic418967fa.accept_10_5_4_1_1_842 45 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 154 261 (accept_3_5 44 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 154 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 154 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 154 261
  (Polychromatic418967fa.accept_12_6_10_9_1_531 42 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 154 261 (accept_3_5 41 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 154 261 (Polychromatic418967fa.accept_15_10_4_6_1_2129 40 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 154 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 154 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 154 261 (accept_3_5 38 154 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 154 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 154 261
  (Polychromatic418967fa.accept_13_10_11_1_1_2152 36 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 154 261 (accept_3_5 35 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 154 261 (Polychromatic418967fa.accept_13_8_11_1_1_3789 34 154 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 154 261 (Polychromatic418967fa.accept_13_7_11_1_1_2903 33 154
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 154 261 (accept_3_5 32 154
  261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 154 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 31 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 154 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 30 154 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 154 261 (accept_3_5 29 154 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 154 261 (Polychromatic418967fa.accept_15_13_4_6_1_3046 28 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 154 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 154 261 (accept_3_5 26 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 154 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 154 261 (Polychromatic418967fa.accept_15_9_4_6_1_3075 24 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 154 261 (accept_3_5 23 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 154 261 (Polychromatic418967fa.accept_13_9_11_1_1_1375 22 154
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 154 261
  (Polychromatic418967fa.accept_13_8_11_1_1_3789 21 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 154 261 (accept_3_5 20 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 154 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 154 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 18 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 154 261 (accept_3_5 17 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 154 261 (Polychromatic418967fa.accept_13_3_11_1_1_2122 16 154
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 154 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 154 261 (accept_3_5 14 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 154 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 154 261 (Polychromatic418967fa.accept_13_12_11_1_1_2920 12 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 154 261 (accept_3_5 11 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 154 261 (Polychromatic418967fa.accept_13_10_11_1_1_2152 10 154
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 154 261
  (Polychromatic418967fa.accept_13_9_11_1_1_1375 9 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 154 261 (accept_3_5 8 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  154 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 154 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 6 154 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 154 261 (accept_3_5 5 154 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 154 261 (Polychromatic418967fa.accept_19_4_2_14_1_10651 4 154 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 154 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 3 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 154 261 (accept_3_5 2 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  154 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 154 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 154
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 109 153 261 (Eq.refl Bool.true) (allA_succ_of_gcd 108 153 261 9 12 17 29 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 153 261
  (Polychromatic418967fa.accept_16_11_9_5_1_4412 107 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 106 153 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 106 153 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 105 153 261 3 35 51 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 104 153 261
  (Polychromatic418967fa.accept_19_9_1_14_1_1372 104 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 153 261 (Polychromatic418967fa.accept_20_3_13_1_1_8886 103 153 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 153 261 3 34 51 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 153 261
  (Polychromatic418967fa.accept_7_3_6_2_1_90 101 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 153 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 100 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 99 153 261 9 11 17 29 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 153 261 (Polychromatic418967fa.accept_10_8_3_1_1_1316
  98 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 153 261
  (Polychromatic418967fa.accept_11_9_10_8_1_444 97 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 153 261 3 32 51 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 153 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 95 153 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 153 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 94
  153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 153 261 3 31 51 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 153 261
  (Polychromatic418967fa.accept_7_1_6_2_1_18 92 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 153 261 (Polychromatic418967fa.accept_15_1_3_6_1_621 91 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 153 261 9 10 17 29 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 153 261
  (Polychromatic418967fa.accept_13_11_10_1_1_1409 89 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 153 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 88 153 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 153 261 3 29 51 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 153 261
  (Polychromatic418967fa.accept_11_9_10_8_1_444 86 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 153 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 85 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 153 261 3 28 51 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 153 261 (Polychromatic418967fa.accept_20_3_13_1_1_8886
  83 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 153 261
  (Polychromatic418967fa.accept_10_2_3_1_1_481 82 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 153 261 9 9 17 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 80 153 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 80 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 153 261 (Polychromatic418967fa.accept_21_16_6_9_1_8464 79 153
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 153 261 3 26 51 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 153 261
  (Polychromatic418967fa.accept_16_13_9_5_1_3302 77 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 153 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 76 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 153 261 3 25 51 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 153 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 74
  153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 153 261
  (Polychromatic418967fa.accept_7_3_6_2_1_90 73 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 153 261 9 8 17 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 153 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 71 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 153 261 (Polychromatic418967fa.accept_15_10_3_6_1_3042 70 153
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 153 261 3 23 51 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 153 261
  (Polychromatic418967fa.accept_8_4_1_5_1_186 68 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 153 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 67 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 153 261 3 22 51 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 153 261 (Polychromatic418967fa.accept_15_5_3_6_1_2128
  65 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 153 261
  (Polychromatic418967fa.accept_7_1_6_2_1_18 64 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 153 261 9 7 17 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 153 261 (Polychromatic418967fa.accept_10_2_3_1_1_481 62 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 153 261 (Polychromatic418967fa.accept_13_9_10_1_1_1389 61 153
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 153 261 3 20 51 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 153 261
  (Polychromatic418967fa.accept_7_3_6_2_1_90 59 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 153 261 (Polychromatic418967fa.accept_10_8_3_1_1_1316 58 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 153 261 3 19 51 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 153 261 (Polychromatic418967fa.accept_13_4_10_1_1_1390
  56 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 153 261
  (Polychromatic418967fa.accept_15_10_3_6_1_3042 55 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 153 261 9 6 17 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 153 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 53 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 153 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 52 153 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 153 261 3 17 51 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 153 261
  (Polychromatic418967fa.accept_7_1_6_2_1_18 50 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 153 261 (Polychromatic418967fa.accept_16_1_9_5_1_5443 49 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 153 261 3 16 51 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 153 261 (Polychromatic418967fa.accept_19_9_1_14_1_1372
  47 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 153 261
  (Polychromatic418967fa.accept_7_4_6_2_1_451 46 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 153 261 9 5 17 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 153 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 44 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 153 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 43 153 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 153 261 3 14 51 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 153 261
  (Polychromatic418967fa.accept_15_11_3_6_1_1306 41 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 153 261 (Polychromatic418967fa.accept_15_10_3_6_1_3042 40 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 153 261 3 13 51 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 153 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 38
  153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 153 261
  (Polychromatic418967fa.accept_13_11_10_1_1_1409 37 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 36 153 261 9 4 17 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 35 153 261 (Polychromatic418967fa.accept_13_9_10_1_1_1389 35 153 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 153 261
  (Polychromatic418967fa.accept_19_15_1_14_1_14574 34 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 33 153 261 3 11 51 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 32 153 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 32 153 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 153 261
  (Polychromatic418967fa.accept_7_3_6_2_1_90 31 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 153 261 3 10 51 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 153 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 29 153 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 153 261 (Polychromatic418967fa.accept_8_4_1_5_1_186
  28 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 153 261 9 3 17 29
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 153 261
  (Polychromatic418967fa.accept_15_11_3_6_1_1306 26 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 153 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 25 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 153 261 3 8 51 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 153 261 (Polychromatic418967fa.accept_20_3_13_1_1_8886
  23 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 153 261
  (Polychromatic418967fa.accept_7_1_6_2_1_18 22 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 153 261 3 7 51 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 153 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 20 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 153 261 (Polychromatic418967fa.accept_25_19_3_11_1_12503 19
  153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 153 261 9 2 17 29 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 153 261
  (Polychromatic418967fa.accept_7_3_6_2_1_90 17 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 153 261 (Polychromatic418967fa.accept_15_1_3_6_1_621 16 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 153 261 3 5 51 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 153 261 (Polychromatic418967fa.accept_16_14_9_5_1_4388
  14 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 153 261
  (Polychromatic418967fa.accept_16_13_9_5_1_3302 13 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 153 261 3 4 51 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 153 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 11 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 153 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 10 153 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 153 261 9 1 17 29 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 153 261
  (Polychromatic418967fa.accept_7_1_6_2_1_18 8 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 153 261 (Polychromatic418967fa.accept_21_7_6_9_1_8463 7 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 153 261 3 2 51 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 153 261 (Polychromatic418967fa.accept_15_5_3_6_1_2128 5 153 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 153 261
  (Polychromatic418967fa.accept_7_4_6_2_1_451 4 153 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 153 261 3 1 51 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 153 261 (Polychromatic418967fa.accept_10_2_3_1_1_481 2 153 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 153 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 1 153 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 153
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 110 152 261 (Eq.refl Bool.true) (allA_succ_of_accept 109 152 261 (accept_3_4 109 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 152 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 108 152
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 107 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 152 261 (accept_3_4 106 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 152 261 (Polychromatic418967fa.accept_14_7_12_9_1_2926 105 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 104 152 261 (Polychromatic418967fa.accept_25_4_2_11_1_15904 104 152 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 152 261 (accept_3_4 103 152 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 152 261 (Polychromatic418967fa.accept_7_4_5_2_1_243
  102 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 101 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 152 261 (accept_3_4 100 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 152 261 (Polychromatic418967fa.accept_10_9_2_1_1_840 99 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 152 261 (Polychromatic418967fa.accept_11_10_9_8_1_1974 98 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 152 261 (accept_3_4 97 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 152 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 96 152
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 95 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 152 261 (accept_3_4 94 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 152 261 (Polychromatic418967fa.accept_10_3_2_1_1_839 93 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 152 261 (Polychromatic418967fa.accept_16_12_8_5_1_3316 92 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 152 261 (accept_3_4 91 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 152 261 (Polychromatic418967fa.accept_12_6_8_9_1_553 90 152
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 89 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 152 261 (accept_3_4 88 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 152 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 87 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 152 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 86 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 152 261 (accept_3_4 85 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 152 261 (Polychromatic418967fa.accept_13_6_9_1_1_5604 84 152
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 83 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 152 261 (accept_3_4 82 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 152 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 81 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 152 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 80 152 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 152 261 (accept_3_4 79 152 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 152 261 (Polychromatic418967fa.accept_12_6_8_9_1_553 78 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 77 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 152 261 (accept_3_4 76 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 152 261 (Polychromatic418967fa.accept_13_10_9_1_1_5609 75 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 152 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 74 152 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 152 261 (accept_3_4 73 152 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 152 261 (Polychromatic418967fa.accept_15_12_2_6_1_2127 72 152 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 71 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 152 261 (accept_3_4 70 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 152 261 (Polychromatic418967fa.accept_10_9_2_1_1_840 69 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 152 261 (Polychromatic418967fa.accept_15_8_2_6_1_2125 68 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 152 261 (accept_3_4 67 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 152 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 66 152 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 65 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 152 261 (accept_3_4 64 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 152 261 (Polychromatic418967fa.accept_10_3_2_1_1_839 63 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 152 261 (Polychromatic418967fa.accept_13_10_9_1_1_5609 62 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 152 261 (accept_3_4 61 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 152 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 60 152 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 59 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 152 261 (accept_3_4 58 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 152 261 (Polychromatic418967fa.accept_13_5_9_1_1_1405 57 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 152 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 56 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 152 261 (accept_3_4 55 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 152 261 (Polychromatic418967fa.accept_11_10_9_8_1_1974 54 152
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 53 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 152 261 (accept_3_4 52 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 152 261 (Polychromatic418967fa.accept_16_3_8_5_1_6790 51 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 152 261 (Polychromatic418967fa.accept_13_11_9_1_1_1407 50 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 152 261 (accept_3_4 49 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 152 261 (Polychromatic418967fa.accept_27_21_17_18_1_15967 48
  152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 47 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 152 261 (accept_3_4 46 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 152 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 45 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 152 261 (Polychromatic418967fa.accept_13_5_9_1_1_1405 44 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 152 261 (accept_3_4 43 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 152 261 (Polychromatic418967fa.accept_12_6_8_9_1_553 42 152
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 41 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 152 261 (accept_3_4 40 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 152 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 39 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 152 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 38 152 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 152 261 (accept_3_4 37 152 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 152 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 36 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 35 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 152 261 (accept_3_4 34 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 152 261 (Polychromatic418967fa.accept_10_3_2_1_1_839 33 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 152 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 32 152 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 152 261 (accept_3_4 31 152 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 152 261 (Polychromatic418967fa.accept_12_6_8_9_1_553 30 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 29 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 152 261 (accept_3_4 28 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 152 261 (Polychromatic418967fa.accept_15_12_2_6_1_2127 27 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 152 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 26 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 152 261 (accept_3_4 25 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 152 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 24 152 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 23 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 152 261 (accept_3_4 22 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 152 261 (Polychromatic418967fa.accept_11_10_9_8_1_1974 21 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 152 261 (Polychromatic418967fa.accept_16_4_8_5_1_3317 20 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 152 261 (accept_3_4 19 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 152 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 18 152 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 17 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 152 261 (accept_3_4 16 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 152 261 (Polychromatic418967fa.accept_13_2_9_1_1_67 15 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 152 261 (Polychromatic418967fa.accept_21_14_5_9_1_8526 14 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 152 261 (accept_3_4 13 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 152 261 (Polychromatic418967fa.accept_15_12_2_6_1_2127 12 152
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 11 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 152 261 (accept_3_4 10 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  152 261 (Polychromatic418967fa.accept_10_9_2_1_1_840 9 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 152 261 (Polychromatic418967fa.accept_13_8_9_1_1_2147 8 152 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 152 261 (accept_3_4 7 152 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 152 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 6 152 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 152 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 5 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 152 261 (accept_3_4 4 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  152 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 3 152 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 152 261 (Polychromatic418967fa.accept_13_2_9_1_1_67 2 152 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 152 261 (accept_3_4 1 152 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 152
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 111 151 261 (Eq.refl Bool.true) (allA_succ_of_accept 110 151 261 (accept_3_5 110 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 151 261 (Polychromatic418967fa.accept_13_5_8_1_1_2161 109 151
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 151 261
  (Polychromatic418967fa.accept_15_3_1_6_1_206 108 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 151 261 (accept_3_5 107 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 151 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 106 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 151 261 (Polychromatic418967fa.accept_19_10_18_14_1_7867 105 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 151 261 (accept_3_5 104 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 151 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 103 151
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 151 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 102 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 151 261 (accept_3_5 101 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 151 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 100 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 151 261 (Polychromatic418967fa.accept_12_3_7_9_1_1009 99 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 151 261 (accept_3_5 98 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 151 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 97 151 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 151 261
  (Polychromatic418967fa.accept_7_5_4_2_1_235 96 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 151 261 (accept_3_5 95 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 151 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 151 261 (Polychromatic418967fa.accept_15_3_1_6_1_206 93 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 151 261 (accept_3_5 92 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 151 261 (Polychromatic418967fa.accept_16_11_7_5_1_4364 91 151
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 151 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 90 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 151 261 (accept_3_5 89 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 151 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 88 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 151 261 (Polychromatic418967fa.accept_12_3_7_9_1_1009 87 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 151 261 (accept_3_5 86 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 151 261 (Polychromatic418967fa.accept_13_7_8_1_1_2145 85 151
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 151 261
  (Polychromatic418967fa.accept_13_6_8_1_1_2913 84 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 151 261 (accept_3_5 83 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 151 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 151 261 (Polychromatic418967fa.accept_21_18_4_9_1_8484 81 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 151 261 (accept_3_5 80 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 151 261 (Polychromatic418967fa.accept_19_3_18_14_1_5020 79 151
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 151 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 78 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 151 261 (accept_3_5 77 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 151 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 151 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 75 151 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 151 261 (accept_3_5 74 151 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 151 261 (Polychromatic418967fa.accept_19_16_18_14_1_3562 73 151 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 151 261
  (Polychromatic418967fa.accept_13_7_8_1_1_2145 72 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 151 261 (accept_3_5 71 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 151 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 151 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 69 151 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 151 261 (accept_3_5 68 151 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 151 261 (Polychromatic418967fa.accept_15_7_1_6_1_6150 67 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 151 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 66 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 151 261 (accept_3_5 65 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 151 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 151 261 (Polychromatic418967fa.accept_12_3_7_9_1_1009 63 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 151 261 (accept_3_5 62 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 151 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 61 151 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 151 261
  (Polychromatic418967fa.accept_16_12_7_5_1_1412 60 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 151 261 (accept_3_5 59 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 151 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 151 261 (Polychromatic418967fa.accept_13_5_8_1_1_2161 57 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 151 261 (accept_3_5 56 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 151 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 55 151 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 151 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 54 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 151 261 (accept_3_5 53 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 151 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 151 261 (Polychromatic418967fa.accept_12_3_7_9_1_1009 51 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 151 261 (accept_3_5 50 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 151 261 (Polychromatic418967fa.accept_25_24_1_11_1_15966 49
  151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 151 261
  (Polychromatic418967fa.accept_7_6_4_2_1_236 48 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 151 261 (accept_3_5 47 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 151 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 151 261 (Polychromatic418967fa.accept_13_6_8_1_1_2913 45 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 151 261 (accept_3_5 44 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 151 261 (Polychromatic418967fa.accept_16_11_7_5_1_4364 43 151
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 151 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 42 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 151 261 (accept_3_5 41 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 151 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 151 261 (Polychromatic418967fa.accept_12_3_7_9_1_1009 39 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 151 261 (accept_3_5 38 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 151 261 (Polychromatic418967fa.accept_13_11_8_1_1_3815 37 151
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 151 261
  (Polychromatic418967fa.accept_20_16_11_1_1_10407 36 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 151 261 (accept_3_5 35 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 151 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 151 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 151 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 33 151 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 151 261 (accept_3_5 32 151 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 151 261 (Polychromatic418967fa.accept_13_5_8_1_1_2161
  31 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 151 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 30 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 151 261 (accept_3_5 29 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 151 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 151 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 27 151 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 151 261 (accept_3_5 26 151 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 151 261 (Polychromatic418967fa.accept_13_12_8_1_1_825 25 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 151 261
  (Polychromatic418967fa.accept_13_11_8_1_1_3815 24 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 151 261 (accept_3_5 23 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 151 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 151 261 (Polychromatic418967fa.accept_18_3_7_9_1_5486 21 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 151 261 (accept_3_5 20 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 151 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 19 151 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 151 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 151 261 (accept_3_5 17 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 151 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 151 261 (Polychromatic418967fa.accept_12_3_7_9_1_1009 15 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 151 261 (accept_3_5 14 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 151 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 13 151 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 151 261
  (Polychromatic418967fa.accept_7_5_4_2_1_235 12 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 151 261 (accept_3_5 11 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 151 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 151 261 (Polychromatic418967fa.accept_13_9_8_1_1_824 9 151 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 151 261 (accept_3_5 8 151 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 151 261 (Polychromatic418967fa.accept_13_7_8_1_1_2145 7 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 151 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 151 261 (accept_3_5 5 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  151 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 151 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 151 261 (Polychromatic418967fa.accept_12_3_7_9_1_1009 3 151 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 151 261 (accept_3_5 2 151 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 151 261 (Polychromatic418967fa.accept_19_1_18_14_1_6392 1 151 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 151
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 112 150 261 (Eq.refl Bool.true) (allA_succ_of_gcd 111 150 261 3 37 50 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 110 150 261
  (Polychromatic418967fa.accept_7_5_3_2_1_249 110 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 150 261 (Polychromatic418967fa.accept_17_7_14_6_1_4882 109 150 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 150 261 3 36 50 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 150 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 107 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 150 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 106 150 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 105 150 261 3 35 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 104 150 261 (Polychromatic418967fa.accept_7_6_3_2_1_461
  104 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 150 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 103 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 150 261 3 34 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 150 261 (Polychromatic418967fa.accept_21_17_3_9_1_8524 101 150 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 150 261
  (Polychromatic418967fa.accept_12_4_6_9_1_548 100 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 99 150 261 3 33 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 98 150 261 (Polychromatic418967fa.accept_12_2_6_9_1_19 98 150 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 150 261 (Polychromatic418967fa.accept_7_6_3_2_1_461
  97 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 150 261 3 32 50 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 150 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 95 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 150 261 (Polychromatic418967fa.accept_12_10_6_9_1_549 94 150 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 150 261 3 31 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 150 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 92
  150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 150 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 91 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 150 261 3 30 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 150 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 89 150 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 150 261 (Polychromatic418967fa.accept_12_4_6_9_1_548
  88 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 150 261 3 29 50 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 150 261
  (Polychromatic418967fa.accept_12_2_6_9_1_19 86 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 150 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 85 150 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 150 261 3 28 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 150 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 83
  150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 150 261
  (Polychromatic418967fa.accept_7_5_3_2_1_249 82 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 150 261 3 27 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 150 261 (Polychromatic418967fa.accept_12_8_6_9_1_1608 80 150 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 150 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 79 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 150 261 3 26 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 150 261 (Polychromatic418967fa.accept_19_1_17_14_1_7882 77 150 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 150 261
  (Polychromatic418967fa.accept_7_6_3_2_1_461 76 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 150 261 3 25 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 150 261 (Polychromatic418967fa.accept_12_2_6_9_1_19 74 150 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 150 261 (Polychromatic418967fa.accept_13_8_7_1_1_1385
  73 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 150 261 3 24 50 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 150 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 71 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 150 261 (Polychromatic418967fa.accept_11_4_7_8_1_1926 70 150 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 150 261 3 23 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 150 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 68
  150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 150 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 67 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 150 261 3 22 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 150 261 (Polychromatic418967fa.accept_16_1_6_5_1_4385 65 150 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 150 261
  (Polychromatic418967fa.accept_7_1_3_2_1_13 64 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 150 261 3 21 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 150 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 62 150 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 150 261 (Polychromatic418967fa.accept_7_5_3_2_1_249
  61 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 150 261 3 20 50 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 150 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 150 261 (Polychromatic418967fa.accept_12_10_6_9_1_549 58 150 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 150 261 3 19 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 150 261 (Polychromatic418967fa.accept_12_8_6_9_1_1608
  56 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 150 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 55 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 150 261 3 18 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 150 261 (Polychromatic418967fa.accept_19_15_17_14_1_1370 53 150 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 150 261
  (Polychromatic418967fa.accept_12_4_6_9_1_548 52 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 150 261 3 17 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 150 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 50 150 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 150 261 (Polychromatic418967fa.accept_16_1_6_5_1_4385
  49 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 150 261 3 16 50 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 150 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 150 261 (Polychromatic418967fa.accept_12_10_6_9_1_549 46 150 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 150 261 3 15 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 150 261 (Polychromatic418967fa.accept_12_8_6_9_1_1608
  44 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 150 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 43 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 150 261 3 14 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 150 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 41 150 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 150 261 (Polychromatic418967fa.accept_7_5_3_2_1_249
  40 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 150 261 3 13 50 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 150 261
  (Polychromatic418967fa.accept_12_2_6_9_1_19 38 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 150 261 (Polychromatic418967fa.accept_11_4_7_8_1_1926 37 150 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 150 261 3 12 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 150 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 35
  150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 150 261
  (Polychromatic418967fa.accept_7_6_3_2_1_461 34 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 150 261 3 11 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 150 261 (Polychromatic418967fa.accept_12_8_6_9_1_1608 32 150 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 150 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 31 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 150 261 3 10 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 150 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 29 150 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 150 261 (Polychromatic418967fa.accept_12_4_6_9_1_548
  28 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 150 261 3 9 50 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 150 261
  (Polychromatic418967fa.accept_7_5_3_2_1_249 26 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 150 261 (Polychromatic418967fa.accept_17_8_14_6_1_8727 25 150 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 150 261 3 8 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 150 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 23
  150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 150 261
  (Polychromatic418967fa.accept_7_1_3_2_1_13 22 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 150 261 3 7 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 150 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 20 150 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 150 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 150 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 150 261 3 6 50 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 150 261
  (Polychromatic418967fa.accept_16_1_6_5_1_4385 17 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 150 261 (Polychromatic418967fa.accept_12_4_6_9_1_548 16 150 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 150 261 3 5 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 150 261 (Polychromatic418967fa.accept_12_2_6_9_1_19 14
  150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 150 261
  (Polychromatic418967fa.accept_7_6_3_2_1_461 13 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 150 261 3 4 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 150 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 150 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 150 261 (Polychromatic418967fa.accept_12_10_6_9_1_549 10 150
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 150 261 3 3 50 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 150 261
  (Polychromatic418967fa.accept_7_1_3_2_1_13 8 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 150 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 150 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 150 261 3 2 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 150 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 5 150 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 150 261
  (Polychromatic418967fa.accept_11_4_7_8_1_1926 4 150 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 150 261 3 1 50 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 150 261 (Polychromatic418967fa.accept_12_2_6_9_1_19 2 150 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 150 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 1 150 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 150
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 113 149 261 (Eq.refl Bool.true) (allA_succ_of_accept 112 149 261 (accept_3_4 112 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 149 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 111 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 110 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 149 261 (accept_3_4 109 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 149 261 (Polychromatic418967fa.accept_10_8_9_1_1_189 108 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 149 261 (Polychromatic418967fa.accept_13_3_6_1_1_3797 107 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 149 261 (accept_3_4 106 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 149 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 105 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 104 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 149 261 (accept_3_4 103 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 149 261 (Polychromatic418967fa.accept_10_2_9_1_1_185 102 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 149 261 (Polychromatic418967fa.accept_21_17_2_9_1_6867 101 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 149 261 (accept_3_4 100 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 149 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 99 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 98 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 149 261 (accept_3_4 97 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 149 261 (Polychromatic418967fa.accept_13_5_6_1_1_822 96 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 149 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 95 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 149 261 (accept_3_4 94 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 149 261 (Polychromatic418967fa.accept_13_2_6_1_1_3807 93 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 92 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 149 261 (accept_3_4 91 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 149 261 (Polychromatic418967fa.accept_20_10_9_1_1_3076 90 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 149 261 (Polychromatic418967fa.accept_19_13_16_14_1_3517 89 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 149 261 (accept_3_4 88 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 149 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 87 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 86 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 149 261 (accept_3_4 85 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 149 261 (Polychromatic418967fa.accept_15_9_14_6_1_3004 84 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 149 261 (Polychromatic418967fa.accept_13_5_6_1_1_822 83 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 149 261 (accept_3_4 82 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 149 261 (Polychromatic418967fa.accept_13_3_6_1_1_3797 81 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 80 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 149 261 (accept_3_4 79 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 149 261 (Polychromatic418967fa.accept_10_8_9_1_1_189 78 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 149 261 (Polychromatic418967fa.accept_21_14_2_9_1_6864 77 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 149 261 (accept_3_4 76 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 149 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 75 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 74 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 149 261 (accept_3_4 73 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 149 261 (Polychromatic418967fa.accept_10_2_9_1_1_185 72 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 149 261 (Polychromatic418967fa.accept_22_5_17_19_1_12866 71 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 149 261 (accept_3_4 70 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 149 261 (Polychromatic418967fa.accept_11_3_6_8_1_1924 69 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 68 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 149 261 (accept_3_4 67 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 149 261 (Polychromatic418967fa.accept_18_12_5_9_1_6896 66 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 149 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 65 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 149 261 (accept_3_4 64 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 149 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 63 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 62 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 149 261 (accept_3_4 61 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 149 261 (Polychromatic418967fa.accept_13_8_6_1_1_3808 60 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 149 261 (Polychromatic418967fa.accept_13_7_6_1_1_368 59 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 149 261 (accept_3_4 58 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 149 261 (Polychromatic418967fa.accept_13_5_6_1_1_822 57 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 56 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 149 261 (accept_3_4 55 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 149 261 (Polychromatic418967fa.accept_13_2_6_1_1_3807 54 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 149 261 (Polychromatic418967fa.accept_15_8_14_6_1_3003 53 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 149 261 (accept_3_4 52 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 149 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 51 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 50 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 149 261 (accept_3_4 49 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 149 261 (Polychromatic418967fa.accept_10_8_9_1_1_189 48 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 149 261 (Polychromatic418967fa.accept_11_3_6_8_1_1924 47 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 149 261 (accept_3_4 46 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 149 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 45 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 149 261 (accept_3_4 43 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 149 261 (Polychromatic418967fa.accept_10_2_9_1_1_185 42 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 149 261 (Polychromatic418967fa.accept_13_2_6_1_1_3807 41 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 149 261 (accept_3_4 40 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 149 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 39 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 38 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 149 261 (accept_3_4 37 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 149 261 (Polychromatic418967fa.accept_11_3_6_8_1_1924 36 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 149 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 35 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 149 261 (accept_3_4 34 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 149 261 (Polychromatic418967fa.accept_13_7_6_1_1_368 33 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 149 261 (accept_3_4 31 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 149 261 (Polychromatic418967fa.accept_18_12_5_9_1_6896 30 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 149 261 (Polychromatic418967fa.accept_13_3_6_1_1_3797 29 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 149 261 (accept_3_4 28 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 149 261 (Polychromatic418967fa.accept_12_3_5_9_1_176 27 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 26 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 149 261 (accept_3_4 25 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 149 261 (Polychromatic418967fa.accept_15_9_14_6_1_3004 24 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 149 261 (Polychromatic418967fa.accept_15_8_14_6_1_3003 23 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 149 261 (accept_3_4 22 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 149 261 (Polychromatic418967fa.accept_13_8_6_1_1_3808 21 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 149 261 (accept_3_4 19 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 149 261 (Polychromatic418967fa.accept_10_8_9_1_1_189 18 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 149 261 (Polychromatic418967fa.accept_19_17_16_14_1_10604 17 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 149 261 (accept_3_4 16 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 149 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 15 149
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 14 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 149 261 (accept_3_4 13 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 149 261 (Polychromatic418967fa.accept_10_2_9_1_1_185 12 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 149 261 (Polychromatic418967fa.accept_17_11_13_6_1_2625 11 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 149 261 (accept_3_4 10 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 149 261 (Polychromatic418967fa.accept_13_9_6_1_1_2902 9 149 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 149 261 (accept_3_4 7 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  149 261 (Polychromatic418967fa.accept_21_6_2_9_1_5292 6 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 149 261 (Polychromatic418967fa.accept_10_5_9_1_1_187 5 149 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 149 261 (accept_3_4 4 149 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 149 261 (Polychromatic418967fa.accept_11_3_6_8_1_1924 3 149 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 149 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 2 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 149 261 (accept_3_4 1 149 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 149
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 114 148 261 (Eq.refl Bool.true) (allA_succ_of_accept 113 148 261 (accept_3_5 113 148 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 148 261 (Polychromatic418967fa.accept_11_2_5_8_1_470 112 148
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 148 261
  (Polychromatic418967fa.accept_7_6_1_2_1_230 111 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 148 261 (accept_3_5 110 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 109 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 108 148 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 108 148 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 148 261 (accept_3_5 107 148 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 148 261 (Polychromatic418967fa.accept_19_11_15_14_1_5018 106
  148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 148 261
  (Polychromatic418967fa.accept_8_1_4_5_1_48 105 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 148 261 (accept_3_5 104 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 103 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 148 261 (Polychromatic418967fa.accept_11_3_5_8_1_458 102 148 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 148 261 (accept_3_5 101 148 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 148 261 (Polychromatic418967fa.accept_13_9_5_1_1_1382 100 148
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 148 261
  (Polychromatic418967fa.accept_10_9_8_1_1_1331 99 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 148 261 (accept_3_5 98 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 97 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 148 261 (Polychromatic418967fa.accept_17_11_12_6_1_6070 96 148 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 148 261 (accept_3_5 95 148 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 148 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 94 148 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 148 261
  (Polychromatic418967fa.accept_10_3_8_1_1_182 93 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 148 261 (accept_3_5 92 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 91 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 148 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 90 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 148 261 (accept_3_5 89 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 148 261 (Polychromatic418967fa.accept_16_8_4_5_1_4379 88 148 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 148 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 87 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 148 261 (accept_3_5 86 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 85 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 148 261 (Polychromatic418967fa.accept_13_6_5_1_1_834 84 148 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 148 261 (accept_3_5 83 148 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 148 261 (Polychromatic418967fa.accept_13_4_5_1_1_833 82 148
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 148 261
  (Polychromatic418967fa.accept_8_1_4_5_1_48 81 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 148 261 (accept_3_5 80 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 79 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 148 261 (Polychromatic418967fa.accept_12_6_4_9_1_544 78 148 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 148 261 (accept_3_5 77 148 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 148 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 76 148 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 148 261
  (Polychromatic418967fa.accept_19_18_15_14_1_5017 75 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 148 261 (accept_3_5 74 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 148 261 (Polychromatic418967fa.accept_16_8_4_5_1_4379 72 148
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 148 261 (accept_3_5 71 148
  261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 148 261
  (Polychromatic418967fa.accept_16_6_4_5_1_2272 70 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 69 148 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 69 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 148 261 (accept_3_5 68 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 67 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 148 261 (Polychromatic418967fa.accept_7_3_1_2_1_247
  66 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 148 261 (accept_3_5 65
  148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 148 261
  (Polychromatic418967fa.accept_13_12_5_1_1_1383 64 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 148 261 (Polychromatic418967fa.accept_10_3_8_1_1_182 63 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 148 261 (accept_3_5 62 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 148 261 (Polychromatic418967fa.accept_13_8_5_1_1_1381
  60 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 148 261 (accept_3_5 59
  148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 148 261
  (Polychromatic418967fa.accept_11_3_5_8_1_458 58 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 148 261 (Polychromatic418967fa.accept_8_1_4_5_1_48 57 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 148 261 (accept_3_5 56 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 55 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 148 261 (Polychromatic418967fa.accept_12_6_4_9_1_544
  54 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 148 261 (accept_3_5 53
  148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 148 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 52 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 148 261 (Polychromatic418967fa.accept_13_12_5_1_1_1383 51 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 148 261 (accept_3_5 50 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 148 261 (Polychromatic418967fa.accept_7_6_1_2_1_230
  48 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 148 261 (accept_3_5 47
  148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 148 261
  (Polychromatic418967fa.accept_11_2_5_8_1_470 46 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 148 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 45 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 148 261 (accept_3_5 44 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 43 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 148 261 (Polychromatic418967fa.accept_12_6_4_9_1_544
  42 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 148 261 (accept_3_5 41
  148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 148 261
  (Polychromatic418967fa.accept_16_8_4_5_1_4379 40 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 148 261 (Polychromatic418967fa.accept_10_9_8_1_1_1331 39 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 148 261 (accept_3_5 38 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 148 261 (Polychromatic418967fa.accept_11_3_5_8_1_458
  36 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 148 261 (accept_3_5 35
  148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 148 261
  (Polychromatic418967fa.accept_7_6_1_2_1_230 34 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 148 261 (Polychromatic418967fa.accept_8_1_4_5_1_48 33 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 148 261 (accept_3_5 32 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 31 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 148 261 (Polychromatic418967fa.accept_12_6_4_9_1_544
  30 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 148 261 (accept_3_5 29
  148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 148 261
  (Polychromatic418967fa.accept_16_12_4_5_1_2273 28 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 148 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 27 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 148 261 (accept_3_5 26 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 148 261 (Polychromatic418967fa.accept_7_3_1_2_1_247
  24 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 148 261 (accept_3_5 23
  148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 148 261
  (Polychromatic418967fa.accept_13_9_5_1_1_1382 22 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 148 261 (Polychromatic418967fa.accept_13_8_5_1_1_1381 21 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 148 261 (accept_3_5 20 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 19 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 148 261 (Polychromatic418967fa.accept_12_6_4_9_1_544
  18 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 148 261 (accept_3_5 17
  148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 148 261
  (Polychromatic418967fa.accept_13_3_5_1_1_2144 16 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 148 261 (Polychromatic418967fa.accept_14_1_8_9_1_1312 15 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 148 261 (accept_3_5 14 148 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 148 261
  (Polychromatic418967fa.accept_13_12_5_1_1_1383 12 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 148 261 (accept_3_5 11 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 148 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 10 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 148 261 (Polychromatic418967fa.accept_8_1_4_5_1_48 9 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 148 261 (accept_3_5 8 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 7 148 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 148 261
  (Polychromatic418967fa.accept_7_6_1_2_1_230 6 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 148 261 (accept_3_5 5 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  148 261 (Polychromatic418967fa.accept_13_4_5_1_1_833 4 148 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 148 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 3 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 148 261 (accept_3_5 2 148 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 148 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 148 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 148
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 115 147 261 (Eq.refl Bool.true) (allA_succ_of_gcd 114 147 261 3 38 49 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 147 261
  (Polychromatic418967fa.accept_12_5_3_9_1_541 113 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 147 261 (Polychromatic418967fa.accept_15_7_12_6_1_1327 112 147 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 111 147 261 3 37 49 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 110 147 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 110 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 147 261 (Polychromatic418967fa.accept_12_1_3_9_1_174 109 147 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 147 261 3 36 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 147 261
  (Polychromatic418967fa.accept_12_11_3_9_1_1630 107 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 106 147 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 106 147 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 105 147 261 3 35 49 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 104 147 261
  (Polychromatic418967fa.accept_10_4_7_1_1_471 104 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 147 261 (Polychromatic418967fa.accept_12_7_3_9_1_999 103 147 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 147 261 3 34 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 147 261 (Polychromatic418967fa.accept_12_5_3_9_1_541
  101 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 147 261
  (Polychromatic418967fa.accept_11_1_4_8_1_1918 100 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 99 147 261 3 33 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 98 147 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 98 147 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 147 261 (Polychromatic418967fa.accept_12_1_3_9_1_174
  97 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 147 261 3 32 49 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 147 261
  (Polychromatic418967fa.accept_11_7_4_8_1_1371 95 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 147 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 147 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 147 261 3 31 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 147 261 (Polychromatic418967fa.accept_15_2_12_6_1_3063
  92 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 147 261
  (Polychromatic418967fa.accept_12_7_3_9_1_999 91 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 147 261 3 30 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 147 261 (Polychromatic418967fa.accept_11_1_4_8_1_1918 89 147 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 147 261
  (Polychromatic418967fa.accept_13_10_4_1_1_2142 88 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 147 261 3 29 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 147 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 86 147 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 147 261 (Polychromatic418967fa.accept_12_1_3_9_1_174
  85 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 147 261 3 28 49 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 147 261
  (Polychromatic418967fa.accept_12_11_3_9_1_1630 83 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 147 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 147 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 147 261 3 27 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 147 261 (Polychromatic418967fa.accept_15_5_12_6_1_639
  80 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 147 261
  (Polychromatic418967fa.accept_12_7_3_9_1_999 79 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 147 261 3 26 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 147 261 (Polychromatic418967fa.accept_12_5_3_9_1_541 77 147 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 147 261 (Polychromatic418967fa.accept_10_6_7_1_1_1297
  76 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 147 261 3 25 49 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 147 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 147 261 (Polychromatic418967fa.accept_11_7_4_8_1_1371 73 147 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 147 261 3 24 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 147 261 (Polychromatic418967fa.accept_12_11_3_9_1_1630
  71 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 147 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 70 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 147 261 3 23 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 147 261 (Polychromatic418967fa.accept_13_3_4_1_1_363 68 147 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 147 261 (Polychromatic418967fa.accept_11_1_4_8_1_1918
  67 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 147 261 3 22 49 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 147 261
  (Polychromatic418967fa.accept_12_5_3_9_1_541 65 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 147 261 (Polychromatic418967fa.accept_10_4_7_1_1_471 64 147 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 147 261 3 21 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 147 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 62
  147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 147 261
  (Polychromatic418967fa.accept_12_1_3_9_1_174 61 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 147 261 3 20 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 147 261 (Polychromatic418967fa.accept_12_11_3_9_1_1630 59 147 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 147 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 58 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 147 261 3 19 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 147 261 (Polychromatic418967fa.accept_10_6_7_1_1_1297 56 147 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 147 261
  (Polychromatic418967fa.accept_12_7_3_9_1_999 55 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 147 261 3 18 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 147 261 (Polychromatic418967fa.accept_12_5_3_9_1_541 53 147 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 147 261
  (Polychromatic418967fa.accept_15_7_12_6_1_1327 52 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 147 261 3 17 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 147 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 147 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 147 261 (Polychromatic418967fa.accept_12_1_3_9_1_174
  49 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 147 261 3 16 49 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 147 261
  (Polychromatic418967fa.accept_12_11_3_9_1_1630 47 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 147 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 147 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 147 261 3 15 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 147 261 (Polychromatic418967fa.accept_10_4_7_1_1_471
  44 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 147 261
  (Polychromatic418967fa.accept_12_7_3_9_1_999 43 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 147 261 3 14 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 147 261 (Polychromatic418967fa.accept_12_5_3_9_1_541 41 147 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 147 261 (Polychromatic418967fa.accept_11_7_4_8_1_1371
  40 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 147 261 3 13 49 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 147 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 147 261 (Polychromatic418967fa.accept_12_1_3_9_1_174 37 147 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 147 261 3 12 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 147 261 (Polychromatic418967fa.accept_12_11_3_9_1_1630
  35 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 147 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 34 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 147 261 3 11 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 147 261 (Polychromatic418967fa.accept_15_2_12_6_1_3063 32 147 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 147 261
  (Polychromatic418967fa.accept_12_7_3_9_1_999 31 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 147 261 3 10 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 147 261 (Polychromatic418967fa.accept_11_7_4_8_1_1371 29 147 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 147 261
  (Polychromatic418967fa.accept_20_8_7_1_1_3024 28 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 147 261 3 9 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 147 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 147 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 147 261 (Polychromatic418967fa.accept_12_1_3_9_1_174 25 147
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 147 261 3 8 49 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 147 261
  (Polychromatic418967fa.accept_11_1_4_8_1_1918 23 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 147 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 147 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 147 261 3 7 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 147 261 (Polychromatic418967fa.accept_15_5_12_6_1_639
  20 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 147 261
  (Polychromatic418967fa.accept_12_7_3_9_1_999 19 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 147 261 3 6 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 147 261 (Polychromatic418967fa.accept_12_5_3_9_1_541 17 147 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 147 261 (Polychromatic418967fa.accept_10_6_7_1_1_1297 16 147
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 147 261 3 5 49 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 147 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 147 261 (Polychromatic418967fa.accept_12_1_3_9_1_174 13 147 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 147 261 3 4 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 147 261 (Polychromatic418967fa.accept_12_11_3_9_1_1630
  11 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 147 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 10 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 147 261 3 3 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 147 261 (Polychromatic418967fa.accept_16_8_3_5_1_5512 8 147 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 147 261 (Polychromatic418967fa.accept_11_7_4_8_1_1371 7 147 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 147 261 3 2 49 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 147 261
  (Polychromatic418967fa.accept_12_5_3_9_1_541 5 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 147 261 (Polychromatic418967fa.accept_10_4_7_1_1_471 4 147 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 147 261 3 1 49 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 147 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 147 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 147 261
  (Polychromatic418967fa.accept_11_1_4_8_1_1918 1 147 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 147
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 116 146 261 (Eq.refl Bool.true) (allA_succ_of_accept 115 146 261 (accept_3_4 115 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 146 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 114 146
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 146 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 113 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 146 261 (accept_3_4 112 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 146 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 111 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 146 261 (Polychromatic418967fa.accept_13_6_3_1_1_1413 110 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 146 261 (accept_3_4 109 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 146 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 108 146
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 146 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 107 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 146 261 (accept_3_4 106 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 146 261 (Polychromatic418967fa.accept_10_5_6_1_1_836 105 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 146 261 (Polychromatic418967fa.accept_11_5_3_8_1_454 104 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 146 261 (accept_3_4 103 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 146 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 102 146
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 146 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 101 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 146 261 (accept_3_4 100 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 146 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 146 261 (Polychromatic418967fa.accept_13_7_3_1_1_814 98 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 146 261 (accept_3_4 97 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 146 261 (Polychromatic418967fa.accept_13_5_3_1_1_1398 96 146
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 146 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 95 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 146 261 (accept_3_4 94 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 146 261 (Polychromatic418967fa.accept_11_5_3_8_1_454 93 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 146 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 92 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 146 261 (accept_3_4 91 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 146 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 90 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 146 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 89 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 146 261 (accept_3_4 88 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 146 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 146 261 (Polychromatic418967fa.accept_21_2_20_9_1_2507 86 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 146 261 (accept_3_4 85 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 146 261 (Polychromatic418967fa.accept_13_6_3_1_1_1413 84 146
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 146 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 83 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 146 261 (accept_3_4 82 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 146 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 81 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 146 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 80 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 146 261 (accept_3_4 79 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 146 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 78 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 146 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 77 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 146 261 (accept_3_4 76 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 146 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 146 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 74 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 146 261 (accept_3_4 73 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 146 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 72 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 146 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 71 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 146 261 (accept_3_4 70 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 146 261 (Polychromatic418967fa.accept_13_4_3_1_1_2898 69 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 146 261 (Polychromatic418967fa.accept_22_2_14_19_1_11310 68 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 146 261 (accept_3_4 67 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 146 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 66 146 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 146 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 65 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 146 261 (accept_3_4 64 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 146 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 146 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 62 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 146 261 (accept_3_4 61 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 146 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 60 146 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 146 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 146 261 (accept_3_4 58 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 146 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 57 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 146 261 (Polychromatic418967fa.accept_13_4_3_1_1_2898 56 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 146 261 (accept_3_4 55 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 146 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 54 146
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 146 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 53 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 146 261 (accept_3_4 52 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 146 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 146 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 50 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 146 261 (accept_3_4 49 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 146 261 (Polychromatic418967fa.accept_15_3_11_6_1_3083 48 146 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 146 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 146 261 (accept_3_4 46 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 146 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 45 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 146 261 (Polychromatic418967fa.accept_13_5_3_1_1_1398 44 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 146 261 (accept_3_4 43 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 146 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 42 146
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 146 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 41 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 146 261 (accept_3_4 40 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 146 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 146 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 38 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 146 261 (accept_3_4 37 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 146 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 36 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 146 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 146 261 (accept_3_4 34 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 146 261 (Polychromatic418967fa.accept_13_7_3_1_1_814 33 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 146 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 32 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 146 261 (accept_3_4 31 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 146 261 (Polychromatic418967fa.accept_12_6_2_9_1_537 30 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 146 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 29 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 146 261 (accept_3_4 28 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 146 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 146 261 (Polychromatic418967fa.accept_25_1_21_11_1_15965 26 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 146 261 (accept_3_4 25 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 146 261 (Polychromatic418967fa.accept_7_3_6_2_1_90 24 146 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 146 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 146 261 (accept_3_4 22 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 146 261 (Polychromatic418967fa.accept_17_4_10_6_1_4869 21 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 146 261 (Polychromatic418967fa.accept_13_7_3_1_1_814 20 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 146 261 (accept_3_4 19 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 146 261 (Polychromatic418967fa.accept_7_4_6_2_1_451 18 146 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 146 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 17 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 146 261 (accept_3_4 16 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 146 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 146 261 (Polychromatic418967fa.accept_20_14_6_1_1_3023 14 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 146 261 (accept_3_4 13 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 146 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 12 146
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 146 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 11 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 146 261 (accept_3_4 10 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  146 261 (Polychromatic418967fa.accept_15_9_11_6_1_637 9 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 146 261 (Polychromatic418967fa.accept_7_1_6_2_1_18 8 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 146 261 (accept_3_4 7 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 146 261 (Polychromatic418967fa.accept_11_6_3_8_1_843 6 146 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 146 261
  (Polychromatic418967fa.accept_6_5_2_3_1_81 5 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 146 261 (accept_3_4 4 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  146 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 146 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 146 261 (Polychromatic418967fa.accept_10_2_6_1_1_1296 2 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 146 261 (accept_3_4 1 146 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 146
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 117 145 261 (Eq.refl Bool.true) (allA_succ_of_gcd 116 145 261 29 4 5 9 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 145 261
  (Polychromatic418967fa.accept_7_3_5_2_1_17 115 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 114 145 261 (Polychromatic418967fa.accept_10_4_5_1_1_497 114 145 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 145 261 (accept_3_5 113 145 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 112 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 112 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 145 261
  (Polychromatic418967fa.accept_12_3_1_9_1_202 111 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 145 261 (accept_3_5 110 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 145 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 109 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 108 145 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 108 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 145 261 (accept_3_5 107 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 106 145
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 145 261
  (Polychromatic418967fa.accept_14_7_5_9_1_2911 105 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 145 261 (accept_3_5 104 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 145 261 (Polychromatic418967fa.accept_13_12_2_1_1_2909 103 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 102 145 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 102 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 145 261 (accept_3_5 101 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 100 145
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 145 261
  (Polychromatic418967fa.accept_10_9_5_1_1_1325 99 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 145 261 (accept_3_5 98 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 145 261 (Polychromatic418967fa.accept_13_6_2_1_1_2137 97 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 145 261 (Polychromatic418967fa.accept_10_6_5_1_1_482 96 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 145 261 (accept_3_5 95 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 94 145 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 145 261
  (Polychromatic418967fa.accept_11_5_2_8_1_866 93 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 145 261 (accept_3_5 92 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 145 261 (Polychromatic418967fa.accept_14_7_5_9_1_2911 91 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 145 261 (Polychromatic418967fa.accept_13_12_2_1_1_2909 90 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 145 261 (accept_3_5 89 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 88 145 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 145 261 29 3 5 9 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 145 261 (accept_3_5 86 145 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 145 261
  (Polychromatic418967fa.accept_19_9_12_14_1_4966 85 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 145 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 84 145 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 145 261 (accept_3_5 83 145 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 82 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 145 261
  (Polychromatic418967fa.accept_7_4_5_2_1_243 81 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 145 261 (accept_3_5 80 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 145 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325 79 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 145 261 (Polychromatic418967fa.accept_15_3_10_6_1_632 78 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 145 261 (accept_3_5 77 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 76 145 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 145 261
  (Polychromatic418967fa.accept_12_3_1_9_1_202 75 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 145 261 (accept_3_5 74 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 145 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 73 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 145 261 (Polychromatic418967fa.accept_15_12_10_6_1_2134 72 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 145 261 (accept_3_5 71 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 70 145 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 145 261
  (Polychromatic418967fa.accept_10_9_5_1_1_1325 69 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 145 261 (accept_3_5 68 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 145 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 67 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 145 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 66 145 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 145 261 (accept_3_5 65 145 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 64 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 145 261
  (Polychromatic418967fa.accept_12_3_1_9_1_202 63 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 145 261 (accept_3_5 62 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 145 261 (Polychromatic418967fa.accept_13_9_2_1_1_813 61 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 145 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 60 145 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 145 261 (accept_3_5 59 145 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 58 145 261 29 2 5 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 57 145 261 (Polychromatic418967fa.accept_15_12_10_6_1_2134 57 145 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 145 261 (accept_3_5 56 145 261
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 145 261 (Polychromatic418967fa.accept_13_3_2_1_1_2907
  55 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 145 261
  (Polychromatic418967fa.accept_10_4_5_1_1_497 54 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 145 261 (accept_3_5 53 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 52 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 145 261 (Polychromatic418967fa.accept_12_3_1_9_1_202 51 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 145 261 (accept_3_5 50 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 145 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325 49 145
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 145 261
  (Polychromatic418967fa.accept_13_9_2_1_1_813 48 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 145 261 (accept_3_5 47 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 46 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 145 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 45 145 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 145 261 (accept_3_5 44 145 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 145 261 (Polychromatic418967fa.accept_20_3_5_1_1_4391 43 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 145 261
  (Polychromatic418967fa.accept_13_3_2_1_1_2907 42 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 145 261 (accept_3_5 41 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 40 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 145 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 39 145 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 145 261 (accept_3_5 38 145 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 145 261 (Polychromatic418967fa.accept_17_3_9_6_1_3726 37 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 145 261
  (Polychromatic418967fa.accept_8_4_1_5_1_186 36 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 145 261 (accept_3_5 35 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 34 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 145 261 (Polychromatic418967fa.accept_15_3_10_6_1_632 33 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 145 261 (accept_3_5 32 145 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 145 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 31 145 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 145 261
  (Polychromatic418967fa.accept_20_10_5_1_1_4406 30 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 29 145 261 29 1 5 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 28 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 28 145 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 145 261 (Polychromatic418967fa.accept_11_5_2_8_1_866 27 145
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 145 261 (accept_3_5 26 145
  261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 145 261
  (Polychromatic418967fa.accept_7_4_5_2_1_243 25 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 145 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 24 145 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 145 261 (accept_3_5 23 145 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 22 145 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 145 261 (Polychromatic418967fa.accept_14_7_5_9_1_2911
  21 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 145 261 (accept_3_5 20
  145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 145 261
  (Polychromatic418967fa.accept_10_9_5_1_1_1325 19 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 145 261 (Polychromatic418967fa.accept_7_4_5_2_1_243 18 145 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 145 261 (accept_3_5 17 145 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 16 145 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 145 261 (Polychromatic418967fa.accept_12_3_1_9_1_202
  15 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 145 261 (accept_3_5 14
  145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 145 261
  (Polychromatic418967fa.accept_16_13_1_5_1_5469 13 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 145 261 (Polychromatic418967fa.accept_8_4_1_5_1_186 12 145 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 145 261 (accept_3_5 11 145 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 10 145 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 145 261 (Polychromatic418967fa.accept_10_9_5_1_1_1325
  9 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 145 261 (accept_3_5 8
  145 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 145 261
  (Polychromatic418967fa.accept_14_7_5_9_1_2911 7 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 145 261 (Polychromatic418967fa.accept_10_6_5_1_1_482 6 145 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 145 261 (accept_3_5 5 145 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 145 261 (Polychromatic418967fa.accept_6_4_1_3_1_77 4 145 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 145 261 (Polychromatic418967fa.accept_7_3_5_2_1_17 3
  145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 145 261 (accept_3_5 2 145
  261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 145 261
  (Polychromatic418967fa.accept_15_1_10_6_1_631 1 145 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 145
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 118 144 261 (Eq.refl Bool.true) (allA_succ_of_gcd 117 144 261 9 13 16 29 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 116 144 261
  (Polychromatic418967fa.accept_15_11_9_6_1_1321 116 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 115 144 261 (Polychromatic418967fa.accept_10_5_4_1_1_842 115 144 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 114 144 261 3 38 48 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 144 261
  (Polychromatic418967fa.accept_21_8_18_9_1_5329 113 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 112 144 261 (Polychromatic418967fa.accept_19_17_11_14_1_7858 112 144 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 111 144 261 3 37 48 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 110 144 261
  (Polychromatic418967fa.accept_7_5_4_2_1_235 110 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 144 261 (Polychromatic418967fa.accept_15_4_9_6_1_627 109 144 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 144 261 9 12 16 29 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 144 261 (Polychromatic418967fa.accept_10_7_4_1_1_1319
  107 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 144 261
  (Polychromatic418967fa.accept_15_1_9_6_1_1323 106 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 105 144 261 3 35 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 104 144 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 104 144 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 144 261
  (Polychromatic418967fa.accept_7_5_4_2_1_235 103 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 144 261 3 34 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 144 261 (Polychromatic418967fa.accept_15_11_9_6_1_1321 101 144 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 144 261
  (Polychromatic418967fa.accept_14_2_4_9_1_2121 100 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 99 144 261 9 11 16 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 98 144 261 (Polychromatic418967fa.accept_19_3_11_14_1_7838 98 144 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 144 261
  (Polychromatic418967fa.accept_7_6_4_2_1_236 97 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 144 261 3 32 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 144 261 (Polychromatic418967fa.accept_10_5_4_1_1_842 95 144 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 144 261 (Polychromatic418967fa.accept_15_4_9_6_1_627
  94 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 144 261 3 31 48 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 144 261
  (Polychromatic418967fa.accept_11_4_1_8_1_1366 92 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 144 261 (Polychromatic418967fa.accept_15_1_9_6_1_1323 91 144 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 144 261 9 10 16 29 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 144 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 89
  144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 144 261
  (Polychromatic418967fa.accept_21_4_18_9_1_6899 88 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 144 261 3 29 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 144 261 (Polychromatic418967fa.accept_14_2_4_9_1_2121 86 144 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 144 261
  (Polychromatic418967fa.accept_10_5_4_1_1_842 85 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 144 261 3 28 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 144 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 83 144 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 144 261 (Polychromatic418967fa.accept_7_5_4_2_1_235
  82 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 144 261 9 9 16 29
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 144 261
  (Polychromatic418967fa.accept_21_17_18_9_1_9968 80 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 144 261 (Polychromatic418967fa.accept_15_4_9_6_1_627 79 144 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 144 261 3 26 48 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 144 261
  (Polychromatic418967fa.accept_10_7_4_1_1_1319 77 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 144 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 76 144 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 144 261 3 25 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 144 261 (Polychromatic418967fa.accept_15_14_9_6_1_5093
  74 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 144 261
  (Polychromatic418967fa.accept_19_16_11_14_1_3608 73 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 72 144 261 9 8 16 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 71 144 261 (Polychromatic418967fa.accept_15_11_9_6_1_1321 71 144 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 144 261
  (Polychromatic418967fa.accept_11_4_1_8_1_1366 70 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 144 261 3 23 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 144 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 68 144 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 144 261 (Polychromatic418967fa.accept_10_7_4_1_1_1319
  67 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 144 261 3 22 48 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 144 261
  (Polychromatic418967fa.accept_10_5_4_1_1_842 65 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 144 261 (Polychromatic418967fa.accept_15_4_9_6_1_627 64 144 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 144 261 9 7 16 29 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 144 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 62
  144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 144 261
  (Polychromatic418967fa.accept_7_5_4_2_1_235 61 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 144 261 3 20 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 144 261 (Polychromatic418967fa.accept_11_4_1_8_1_1366 59 144 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 144 261
  (Polychromatic418967fa.accept_14_2_4_9_1_2121 58 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 144 261 3 19 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 144 261 (Polychromatic418967fa.accept_15_11_9_6_1_1321 56 144 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 144 261
  (Polychromatic418967fa.accept_7_6_4_2_1_236 55 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 144 261 9 6 16 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 144 261 (Polychromatic418967fa.accept_19_15_11_14_1_11940 53 144 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 144 261
  (Polychromatic418967fa.accept_21_10_18_9_1_8500 52 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 51 144 261 3 17 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 50 144 261 (Polychromatic418967fa.accept_20_10_4_1_1_8840 50 144 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 144 261
  (Polychromatic418967fa.accept_15_4_9_6_1_627 49 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 144 261 3 16 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 144 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 47 144 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 144 261 (Polychromatic418967fa.accept_15_1_9_6_1_1323
  46 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 144 261 9 5 16 29
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 144 261
  (Polychromatic418967fa.accept_14_2_4_9_1_2121 44 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 144 261 (Polychromatic418967fa.accept_17_9_8_6_1_6050 43 144 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 144 261 3 14 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 144 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 41
  144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 144 261
  (Polychromatic418967fa.accept_7_5_4_2_1_235 40 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 144 261 3 13 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 144 261 (Polychromatic418967fa.accept_21_17_18_9_1_9968 38 144 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 144 261
  (Polychromatic418967fa.accept_10_7_4_1_1_1319 37 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 144 261 9 4 16 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 144 261 (Polychromatic418967fa.accept_10_5_4_1_1_842 35 144 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 144 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 34 144 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 144 261 3 11 48 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 144 261
  (Polychromatic418967fa.accept_17_15_8_6_1_8733 32 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 144 261 (Polychromatic418967fa.accept_15_1_9_6_1_1323 31 144 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 144 261 3 10 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 144 261 (Polychromatic418967fa.accept_15_14_9_6_1_5093
  29 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 144 261
  (Polychromatic418967fa.accept_19_9_11_14_1_10626 28 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 27 144 261 9 3 16 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 26 144 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 26 144 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 144 261
  (Polychromatic418967fa.accept_10_5_4_1_1_842 25 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 144 261 3 8 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 144 261 (Polychromatic418967fa.accept_20_3_4_1_1_11728 23 144 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 144 261 (Polychromatic418967fa.accept_19_3_11_14_1_7838 22 144
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 144 261 3 7 48 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 144 261
  (Polychromatic418967fa.accept_7_6_4_2_1_236 20 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 144 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 19 144 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 144 261 9 2 16 29 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 144 261 (Polychromatic418967fa.accept_10_7_4_1_1_1319
  17 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 144 261
  (Polychromatic418967fa.accept_14_2_4_9_1_2121 16 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 144 261 3 5 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 144 261 (Polychromatic418967fa.accept_15_14_9_6_1_5093 14 144 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 144 261 (Polychromatic418967fa.accept_7_6_4_2_1_236 13 144 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 144 261 3 4 48 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 144 261
  (Polychromatic418967fa.accept_15_11_9_6_1_1321 11 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 144 261 (Polychromatic418967fa.accept_20_10_4_1_1_8840 10 144 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 144 261 9 1 16 29 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 144 261 (Polychromatic418967fa.accept_21_8_18_9_1_5329 8 144 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 144 261
  (Polychromatic418967fa.accept_10_7_4_1_1_1319 7 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 144 261 3 2 48 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 144 261 (Polychromatic418967fa.accept_7_5_4_2_1_235 5 144 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 144 261 (Polychromatic418967fa.accept_11_4_1_8_1_1366 4 144 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 144 261 3 1 48 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 144 261
  (Polychromatic418967fa.accept_14_2_4_9_1_2121 2 144 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 144 261 (Polychromatic418967fa.accept_15_1_9_6_1_1323 1 144 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 144
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 119 143 261 (Eq.refl Bool.true) (allA_succ_of_accept 118 143 261 (accept_3_4 118 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 143 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 117 143
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 143 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 116 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 143 261 (accept_3_4 115 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 143 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 114 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 143 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 113 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 143 261 (accept_3_4 112 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 143 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 111 143
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 143 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 110 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 143 261 (accept_3_4 109 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 143 261 (Polychromatic418967fa.accept_10_8_3_1_1_1316 108 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 143 261 (Polychromatic418967fa.accept_15_2_8_6_1_1340 107 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 143 261 (accept_3_4 106 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 143 261 (Polychromatic418967fa.accept_18_15_17_9_1_4200 105
  143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 143 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 104 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 143 261 (accept_3_4 103 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 143 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 143 261 (Polychromatic418967fa.accept_17_16_7_6_1_7343 101 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 143 261 (accept_3_4 100 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 143 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 99 143 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 143 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 98 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 143 261 (accept_3_4 97 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 143 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 96 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 143 261 (Polychromatic418967fa.accept_23_3_5_8_1_11176 95 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 143 261 (accept_3_4 94 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 143 261 (Polychromatic418967fa.accept_20_13_3_1_1_3065 93 143
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 143 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 92 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 143 261 (accept_3_4 91 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 143 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 143 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 89 143 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 143 261 (accept_3_4 88 143 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 143 261 (Polychromatic418967fa.accept_12_3_11_9_1_193 87 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 143 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 86 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 143 261 (accept_3_4 85 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 143 261 (Polychromatic418967fa.accept_16_4_15_5_1_5537 84 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 143 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 83 143 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 143 261 (accept_3_4 82 143 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 143 261 (Polychromatic418967fa.accept_16_1_15_5_1_708 81 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 143 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 80 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 143 261 (accept_3_4 79 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 143 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 143 261 (Polychromatic418967fa.accept_15_2_8_6_1_1340 77 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 143 261 (accept_3_4 76 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 143 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 75 143 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 143 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 143 261 (accept_3_4 73 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 143 261 (Polychromatic418967fa.accept_10_2_3_1_1_481 72 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 143 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 71 143 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 143 261 (accept_3_4 70 143 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 143 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 69 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 143 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 68 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 143 261 (accept_3_4 67 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 143 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 143 261 (Polychromatic418967fa.accept_16_1_15_5_1_708 65 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 143 261 (accept_3_4 64 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 143 261 (Polychromatic418967fa.accept_12_3_11_9_1_193 63 143
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 143 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 143 261 (accept_3_4 61 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 143 261 (Polychromatic418967fa.accept_21_18_17_9_1_6897 60 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 143 261 (Polychromatic418967fa.accept_15_14_8_6_1_2133 59 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 143 261 (accept_3_4 58 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 143 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 57 143 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 143 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 56 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 143 261 (accept_3_4 55 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 143 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 143 261 (Polychromatic418967fa.accept_19_15_10_14_1_3652 53 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 143 261 (accept_3_4 52 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 143 261 (Polychromatic418967fa.accept_12_3_11_9_1_193 51 143
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 143 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 143 261 (accept_3_4 49 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 143 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 48 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 143 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 47 143 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 143 261 (accept_3_4 46 143 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 143 261 (Polychromatic418967fa.accept_19_7_10_14_1_3599 45 143 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 143 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 44 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 143 261 (accept_3_4 43 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 143 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 143 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 41 143 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 143 261 (accept_3_4 40 143 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 143 261 (Polychromatic418967fa.accept_12_3_11_9_1_193 39 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 143 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 143 261 (accept_3_4 37 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 143 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 36 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 143 261 (Polychromatic418967fa.accept_21_14_17_9_1_5326 35 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 143 261 (accept_3_4 34 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 143 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 33 143 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 143 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 32 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 143 261 (accept_3_4 31 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 143 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 143 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 29 143 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 143 261 (accept_3_4 28 143 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 143 261 (Polychromatic418967fa.accept_7_6_3_2_1_461 27 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 143 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 143 261 (accept_3_4 25 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 143 261 (Polychromatic418967fa.accept_19_5_10_14_1_3598 24 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 143 261 (Polychromatic418967fa.accept_19_4_10_14_1_7833 23 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 143 261 (accept_3_4 22 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 143 261 (Polychromatic418967fa.accept_22_21_11_19_1_15964 21
  143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 143 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 20 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 143 261 (accept_3_4 19 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 143 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 143 261 (Polychromatic418967fa.accept_15_2_8_6_1_1340 17 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 143 261 (accept_3_4 16 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 143 261 (Polychromatic418967fa.accept_7_1_3_2_1_13 15 143 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 143 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 143 261 (accept_3_4 13 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 143 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 12 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 143 261 (Polychromatic418967fa.accept_23_11_5_8_1_14229 11 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 143 261 (accept_3_4 10 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 143 261 (Polychromatic418967fa.accept_22_9_11_19_1_14252 9 143
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 143 261
  (Polychromatic418967fa.accept_6_2_5_3_1_16 8 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 143 261 (accept_3_4 7 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  143 261 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 143 261 (Polychromatic418967fa.accept_7_5_3_2_1_249 5 143 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 143 261 (accept_3_4 4 143 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 143 261 (Polychromatic418967fa.accept_12_3_11_9_1_193 3 143 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 143 261
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 143 261 (accept_3_4 1 143 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 143
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 120 142 261 (Eq.refl Bool.true) (allA_succ_of_accept 119 142 261 (accept_3_5 119 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 142 261 (Polychromatic418967fa.accept_15_13_7_6_1_682 118 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 142 261
  (Polychromatic418967fa.accept_15_12_7_6_1_4013 117 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 142 261 (accept_3_5 116 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 142 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 115 142 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 142 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 114 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 142 261 (accept_3_5 113 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 142 261
  (Polychromatic418967fa.accept_13_8_12_1_1_4662 112 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 142 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 111 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 142 261 (accept_3_5 110 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 142 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 109 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 142 261
  (Polychromatic418967fa.accept_11_9_10_8_1_444 108 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 142 261 (accept_3_5 107 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 142 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 106 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 142 261 (Polychromatic418967fa.accept_14_7_2_9_1_2093 105 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 142 261 (accept_3_5 104 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 142 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 103 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 142 261
  (Polychromatic418967fa.accept_12_6_10_9_1_531 102 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 142 261 (accept_3_5 101 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 142 261 (Polychromatic418967fa.accept_19_5_9_14_1_3505 100 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 99 142 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 142 261 (accept_3_5 98 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 142 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 97 142 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 142 261
  (Polychromatic418967fa.accept_10_6_2_1_1_494 96 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 142 261 (accept_3_5 95 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 142 261 (Polychromatic418967fa.accept_21_10_16_9_1_5302 94 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 142 261 (Polychromatic418967fa.accept_10_3_2_1_1_839 93 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 142 261 (accept_3_5 92 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 142 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 91 142 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 142 261
  (Polychromatic418967fa.accept_12_6_10_9_1_531 90 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 142 261 (accept_3_5 89 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 142 261 (Polychromatic418967fa.accept_14_4_2_9_1_2092 88 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 142 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 142 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 142 261 (accept_3_5 86 142 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 142 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 85 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 142 261
  (Polychromatic418967fa.accept_18_12_16_9_1_4198 84 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 142 261 (accept_3_5 83 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 142 261 (Polychromatic418967fa.accept_19_6_9_14_1_3541 82 142 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 142 261 (Polychromatic418967fa.accept_14_11_2_9_1_5873 81 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 142 261 (accept_3_5 80 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 142 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 79 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 142 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 78 142 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 142 261 (accept_3_5 77 142 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 142 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 76 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 142 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 75 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 142 261 (accept_3_5 74 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 142 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 73 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 142 261 (Polychromatic418967fa.accept_15_12_7_6_1_4013 72 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 142 261 (accept_3_5 71 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 142 261 (Polychromatic418967fa.accept_13_5_12_1_1_2123 70 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 142 261
  (Polychromatic418967fa.accept_10_9_2_1_1_840 69 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 142 261 (accept_3_5 68 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 142 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 142 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 66 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 142 261 (accept_3_5 65 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 142 261 (Polychromatic418967fa.accept_11_9_10_8_1_444 64 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 142 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 142 261 (accept_3_5 62 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 142 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 61 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 142 261 (Polychromatic418967fa.accept_13_8_12_1_1_4662 60 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 142 261 (accept_3_5 59 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 142 261 (Polychromatic418967fa.accept_15_13_7_6_1_682 58 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 142 261
  (Polychromatic418967fa.accept_13_5_12_1_1_2123 57 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 142 261 (accept_3_5 56 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 142 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 142 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 54 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 142 261 (accept_3_5 53 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 142 261 (Polychromatic418967fa.accept_21_10_16_9_1_5302 52 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 142 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 142 261 (accept_3_5 50 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 142 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 49 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 142 261 (Polychromatic418967fa.accept_18_12_16_9_1_4198 48 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 142 261 (accept_3_5 47 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 142 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 46 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 142 261
  (Polychromatic418967fa.accept_21_3_16_9_1_8528 45 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 142 261 (accept_3_5 44 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 142 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 142 261 (Polychromatic418967fa.accept_11_9_10_8_1_444 42 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 142 261 (accept_3_5 41 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 142 261 (Polychromatic418967fa.accept_24_16_22_21_1_5453 40
  142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 142 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 142 261 (accept_3_5 38 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 142 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 37 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 142 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 36 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 142 261 (accept_3_5 35 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 142 261 (Polychromatic418967fa.accept_13_8_12_1_1_4662 34 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 142 261
  (Polychromatic418967fa.accept_10_3_2_1_1_839 33 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 142 261 (accept_3_5 32 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 142 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 142 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 30 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 142 261 (accept_3_5 29 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 142 261 (Polychromatic418967fa.accept_13_2_12_1_1_343 28 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 142 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 142 261 (accept_3_5 26 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 142 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 25 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 142 261 (Polychromatic418967fa.accept_13_11_12_1_1_2154 24 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 142 261 (accept_3_5 23 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 142 261 (Polychromatic418967fa.accept_19_3_9_14_1_3595 22 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 142 261
  (Polychromatic418967fa.accept_13_8_12_1_1_4662 21 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 142 261 (accept_3_5 20 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 142 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 142 261 (Polychromatic418967fa.accept_12_6_10_9_1_531 18 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 142 261 (accept_3_5 17 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 142 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 16 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 142 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 142 261 (accept_3_5 14 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 142 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 13 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 142 261 (Polychromatic418967fa.accept_15_12_7_6_1_4013 12 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 142 261 (accept_3_5 11 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 142 261 (Polychromatic418967fa.accept_16_10_14_5_1_5496 10 142
  261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 142 261
  (Polychromatic418967fa.accept_10_9_2_1_1_840 9 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 142 261 (accept_3_5 8 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  142 261 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 142 261 (Polychromatic418967fa.accept_10_6_2_1_1_494 6 142 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 142 261 (accept_3_5 5 142 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 142 261 (Polychromatic418967fa.accept_14_4_2_9_1_2092 4 142 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 142 261
  (Polychromatic418967fa.accept_4_3_2_1_1_50 3 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 142 261 (accept_3_5 2 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  142 261 (Polychromatic418967fa.accept_6_1_4_3_1_14 1 142 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 142
  261))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 121 141 261 (Eq.refl Bool.true) (allA_succ_of_gcd 120 141 261 3 40 47 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 119 141 261
  (Polychromatic418967fa.accept_18_11_15_9_1_360 119 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 118 141 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 118 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 117 141 261 3 39 47 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 116 141 261
  (Polychromatic418967fa.accept_13_12_11_1_1_2920 116 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 115 141 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 115 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 114 141 261 3 38 47 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 141 261
  (Polychromatic418967fa.accept_13_9_11_1_1_1375 113 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 112 141 261 (Polychromatic418967fa.accept_13_8_11_1_1_3789 112 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 111 141 261 3 37 47 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 110 141 261
  (Polychromatic418967fa.accept_21_5_15_9_1_11534 110 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 141 261 (Polychromatic418967fa.accept_11_10_9_8_1_1974 109 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 141 261 3 36 47 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 141 261
  (Polychromatic418967fa.accept_13_3_11_1_1_2122 107 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 106 141 261 (Polychromatic418967fa.accept_14_8_1_9_1_2085 106 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 105 141 261 3 35 47 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 104 141 261
  (Polychromatic418967fa.accept_7_6_1_2_1_230 104 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 141 261 (Polychromatic418967fa.accept_13_12_11_1_1_2920 103 141 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 141 261 3 34 47 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 141 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 101 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 141 261 (Polychromatic418967fa.accept_13_9_11_1_1_1375 100 141 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 99 141 261 3 33 47 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 141 261
  (Polychromatic418967fa.accept_11_10_9_8_1_1974 98 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 141 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 97 141 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 141 261 3 32 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 141 261 (Polychromatic418967fa.accept_18_5_15_9_1_1919
  95 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 141 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 94 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 93 141 261 3 31 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 92 141 261 (Polychromatic418967fa.accept_14_8_1_9_1_2085 92 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 141 261
  (Polychromatic418967fa.accept_21_7_15_9_1_5289 91 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 141 261 3 30 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 141 261 (Polychromatic418967fa.accept_16_9_13_5_1_2238 89 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 141 261
  (Polychromatic418967fa.accept_13_10_11_1_1_2152 88 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 87 141 261 3 29 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 86 141 261 (Polychromatic418967fa.accept_13_8_11_1_1_3789 86 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 141 261
  (Polychromatic418967fa.accept_13_7_11_1_1_2903 85 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 141 261 3 28 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 141 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 83 141 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 141 261
  (Polychromatic418967fa.accept_16_2_13_5_1_2257 82 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 141 261 3 27 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 141 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 80 141 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 141 261
  (Polychromatic418967fa.accept_17_11_5_6_1_4928 79 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 141 261 3 26 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 141 261 (Polychromatic418967fa.accept_13_12_11_1_1_2920 77 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 141 261
  (Polychromatic418967fa.accept_7_6_1_2_1_230 76 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 141 261 3 25 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 141 261 (Polychromatic418967fa.accept_13_9_11_1_1_1375 74 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 141 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 73 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 141 261 3 24 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 141 261 (Polychromatic418967fa.accept_17_3_5_6_1_4826 71 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 141 261
  (Polychromatic418967fa.accept_18_16_15_9_1_6852 70 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 69 141 261 3 23 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 68 141 261 (Polychromatic418967fa.accept_13_3_11_1_1_2122 68 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 141 261
  (Polychromatic418967fa.accept_21_4_15_9_1_3839 67 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 141 261 3 22 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 141 261 (Polychromatic418967fa.accept_11_10_9_8_1_1974 65 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 141 261
  (Polychromatic418967fa.accept_13_12_11_1_1_2920 64 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 63 141 261 3 21 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 62 141 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 62 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 141 261
  (Polychromatic418967fa.accept_13_9_11_1_1_1375 61 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 141 261 3 20 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 141 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 59 141 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 141 261
  (Polychromatic418967fa.accept_16_10_13_5_1_3292 58 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 57 141 261 3 19 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 56 141 261 (Polychromatic418967fa.accept_16_8_13_5_1_1395 56 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 141 261
  (Polychromatic418967fa.accept_7_6_1_2_1_230 55 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 141 261 3 18 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 141 261 (Polychromatic418967fa.accept_18_17_15_9_1_5542 53 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 141 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 52 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 141 261 3 17 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 141 261 (Polychromatic418967fa.accept_14_8_1_9_1_2085 50 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 141 261
  (Polychromatic418967fa.accept_13_10_11_1_1_2152 49 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 48 141 261 3 16 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 47 141 261 (Polychromatic418967fa.accept_13_8_11_1_1_3789 47 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 141 261
  (Polychromatic418967fa.accept_13_7_11_1_1_2903 46 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 141 261 3 15 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 141 261 (Polychromatic418967fa.accept_19_6_8_14_1_2351 44 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 141 261
  (Polychromatic418967fa.accept_11_10_9_8_1_1974 43 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 141 261 3 14 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 141 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 41 141 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 141 261
  (Polychromatic418967fa.accept_16_8_13_5_1_1395 40 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 141 261 3 13 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 141 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 38 141 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 141 261 (Polychromatic418967fa.accept_17_3_5_6_1_4826
  37 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 141 261 3 12 47 87
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 141 261
  (Polychromatic418967fa.accept_13_9_11_1_1_1375 35 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 141 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 34 141 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 141 261 3 11 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 141 261 (Polychromatic418967fa.accept_11_10_9_8_1_1974
  32 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 141 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 31 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 141 261 3 10 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 141 261 (Polychromatic418967fa.accept_13_3_11_1_1_2122 29 141 261 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 141 261
  (Polychromatic418967fa.accept_17_11_5_6_1_4928 28 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 141 261 3 9 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 141 261 (Polychromatic418967fa.accept_16_10_13_5_1_3292 26 141 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 141 261
  (Polychromatic418967fa.accept_13_12_11_1_1_2920 25 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 24 141 261 3 8 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 23 141 261 (Polychromatic418967fa.accept_13_10_11_1_1_2152 23 141 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 141 261
  (Polychromatic418967fa.accept_13_9_11_1_1_1375 22 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 141 261 3 7 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 141 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 20 141 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 141 261 (Polychromatic418967fa.accept_21_19_15_9_1_11533 19
  141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 141 261 3 6 47 87 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 141 261
  (Polychromatic418967fa.accept_7_3_1_2_1_247 17 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 141 261 (Polychromatic418967fa.accept_13_3_11_1_1_2122 16 141 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 141 261 3 5 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 141 261
  (Polychromatic418967fa.accept_21_14_15_9_1_1339 14 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 141 261 (Polychromatic418967fa.accept_7_6_1_2_1_230 13 141 261 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 141 261 3 4 47 87 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 141 261
  (Polychromatic418967fa.accept_17_11_5_6_1_4928 11 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 141 261 (Polychromatic418967fa.accept_7_3_1_2_1_247 10 141 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 141 261 3 3 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 141 261 (Polychromatic418967fa.accept_13_8_11_1_1_3789 8 141 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 141 261
  (Polychromatic418967fa.accept_13_7_11_1_1_2903 7 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 141 261 3 2 47 87 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 141 261 (Polychromatic418967fa.accept_18_5_15_9_1_1919 5 141 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 141 261 (Polychromatic418967fa.accept_17_4_5_6_1_8717 4 141 261
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 141 261 3 1 47 87 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 141 261
  (Polychromatic418967fa.accept_16_2_13_5_1_2257 2 141 261 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 141 261 (Polychromatic418967fa.accept_16_1_13_5_1_2280 1 141 261 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 141
  261)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (Polychromatic418967fa.branch_261_segment_001))))))))))))))))))))))))))))))))))))))))))))))))))


