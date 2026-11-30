-- Prove2me | Definitions.hex_98.hex_de.Def_Polychromatic418967fa_Branch264_Segment002
-- name    : Polychromatic418967fa_Branch264_Segment002
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:54:05.743048+00:00
-- url     : https://prove2.me/theorems/98deb4e4-641b-468c-b372-a5418c7a9325
-- title:
--   Polychromatic branch proof segment
-- statement:
--   Checked segment of the pinned Polychromatic branch proof. Kernel types, definition values and allowed axioms match the original proof.
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/FourThree/Compute.lean

import Definitions.hex_c1.hex_a3.Def_Polychromatic418967fa_Helpers016
import Definitions.hex_91.hex_a2.Def_Polychromatic418967fa_Branch264_Segment001
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.defProp false

def Polychromatic418967fa.branch_264_segment_002 : allB 192 264 :=
  allB_succ' 74 191 264 (Eq.refl Bool.true) (allA_succ_of_accept 73 191 264 (accept_3_4 73 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 191 264 (Polychromatic418967fa.accept_13_7_9_4_1_918 72 191 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 191 264
  (Polychromatic418967fa.accept_9_8_2_3_1_447 71 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 191 264 (accept_3_4 70 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 191 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 69 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 191 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 68 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 191 264 (accept_3_4 67 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 191 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 66 191 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 191 264
  (Polychromatic418967fa.accept_10_5_1_4_1_1444 65 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 191 264 (accept_3_4 64 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 191 264 (Polychromatic418967fa.accept_14_7_9_12_1_3975 63 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 191 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 62 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 191 264 (accept_3_4 61 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 191 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 60 191 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 191 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 59 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 191 264 (accept_3_4 58 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 191 264 (Polychromatic418967fa.accept_10_7_1_4_1_1447 57 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 191 264 (Polychromatic418967fa.accept_19_18_1_17_1_12076 56 191 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 191 264 (accept_3_4 55 191 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 191 264 (Polychromatic418967fa.accept_19_16_1_17_1_8065 54 191
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 191 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 53 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 191 264 (accept_3_4 52 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 191 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 51 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 191 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 50 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 191 264 (accept_3_4 49 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 191 264 (Polychromatic418967fa.accept_17_14_4_9_1_2792 48 191 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 191 264
  (Polychromatic418967fa.accept_10_7_1_4_1_1447 47 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 191 264 (accept_3_4 46 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 191 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 45 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 191 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 44 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 191 264 (accept_3_4 43 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 191 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 42 191 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 191 264
  (Polychromatic418967fa.accept_9_5_2_3_1_194 41 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 191 264 (accept_3_4 40 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 191 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 39 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 191 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 38 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 191 264 (accept_3_4 37 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 191 264 (Polychromatic418967fa.accept_15_6_11_9_1_3215 36 191 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 191 264
  (Polychromatic418967fa.accept_9_8_2_3_1_447 35 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 191 264 (accept_3_4 34 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 191 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 33 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 191 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 32 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 191 264 (accept_3_4 31 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 191 264 (Polychromatic418967fa.accept_17_13_4_9_1_6390 30 191 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 191 264
  (Polychromatic418967fa.accept_17_12_4_9_1_3889 29 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 191 264 (accept_3_4 28 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 191 264 (Polychromatic418967fa.accept_10_7_1_4_1_1447 27 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 191 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 26 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 191 264 (accept_3_4 25 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 191 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 24 191 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 191 264
  (Polychromatic418967fa.accept_9_5_2_3_1_194 23 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 191 264 (accept_3_4 22 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 191 264 (Polychromatic418967fa.accept_13_8_9_4_1_1552 21 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 191 264 (Polychromatic418967fa.accept_13_7_9_4_1_918 20 191 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 191 264 (accept_3_4 19 191 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 191 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 18 191 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 191 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 17 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 191 264 (accept_3_4 16 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 191 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 191 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 14 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 191 264 (accept_3_4 13 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 191 264 (Polychromatic418967fa.accept_16_12_15_8_1_4586 12 191 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 191 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 11 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 191 264 (accept_3_4 10 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  191 264 (Polychromatic418967fa.accept_16_9_15_8_1_3425 9 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 191 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 8 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 191 264 (accept_3_4 7 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 191 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 6 191 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 191 264
  (Polychromatic418967fa.accept_9_5_2_3_1_194 5 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 191 264 (accept_3_4 4 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  191 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 3 191 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 191 264 (Polychromatic418967fa.accept_15_2_11_9_1_263 2 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 191 264 (accept_3_4 1 191 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 191 264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 75 190 264 (Eq.refl Bool.true) (allA_succ_of_gcd 74 190 264 2 37 95 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 190 264
  (Polychromatic418967fa.accept_7_3_1_5_1_44 73 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 190 264 2 36 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 190 264 (accept_3_5 71 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 190 264 2 35 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 190 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 69 190 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 190 264 2 34 95 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 190 264
  (Polychromatic418967fa.accept_7_4_1_5_1_540 67 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 190 264 2 33 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 190 264 (accept_3_5 65 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 190 264 2 32 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 190 264 (Polychromatic418967fa.accept_13_11_8_4_1_3950 63 190 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 190 264 2 31 95 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 190 264
  (Polychromatic418967fa.accept_9_7_1_3_1_443 61 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 190 264 2 30 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 190 264 (accept_3_5 59 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 190 264 2 29 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 190 264 (Polychromatic418967fa.accept_15_12_10_9_1_798 57 190 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 190 264 2 28 95 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 190 264
  (Polychromatic418967fa.accept_7_6_1_5_1_322 55 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 190 264 2 27 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 190 264 (accept_3_5 53 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 190 264 2 26 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 190 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 51 190 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 190 264 2 25 95 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 190 264
  (Polychromatic418967fa.accept_9_4_1_3_1_190 49 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 190 264 2 24 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 190 264 (accept_3_5 47 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 190 264 2 23 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 190 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 45 190 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 190 264 2 22 95 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 190 264
  (Polychromatic418967fa.accept_9_7_1_3_1_443 43 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 190 264 2 21 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 190 264 (accept_3_5 41 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 190 264 2 20 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 190 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 39 190 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 190 264 2 19 95 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 190 264
  (Polychromatic418967fa.accept_13_11_8_4_1_3950 37 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 190 264 2 18 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 190 264 (accept_3_5 35 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 190 264 2 17 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 190 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 33 190 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 190 264 2 16 95 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 190 264
  (Polychromatic418967fa.accept_7_3_1_5_1_44 31 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 190 264 2 15 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 190 264 (accept_3_5 29 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 190 264 2 14 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 27 190 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 27 190 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 190 264 2 13 95 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 190 264
  (Polychromatic418967fa.accept_7_4_1_5_1_540 25 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 190 264 2 12 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 190 264 (accept_3_5 23 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 190 264 2 11 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 190 264 (Polychromatic418967fa.accept_20_1_10_4_1_7518 21 190 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 190 264 2 10 95 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 190 264
  (Polychromatic418967fa.accept_15_4_10_9_1_4298 19 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 190 264 2 9 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 190 264 (accept_3_5 17 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 190 264 2 8 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 15 190 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 15 190 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 190 264 2 7 95 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 190 264
  (Polychromatic418967fa.accept_7_6_1_5_1_322 13 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 190 264 2 6 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 190 264 (accept_3_5 11 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 190 264 2 5 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 190 264 (Polychromatic418967fa.accept_13_9_8_4_1_937 9 190 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 190 264 2 4 95 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 190 264
  (Polychromatic418967fa.accept_9_7_1_3_1_443 7 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 190 264 2 3 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 190 264 (accept_3_5 5 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 190
  264 2 2 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3
  190 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 3 190 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 2 190 264 2 1 95 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 1 190 264 (Polychromatic418967fa.accept_15_1_10_9_1_1495 1 190 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 190
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 76 189 264 (Eq.refl
  Bool.true) (allA_succ_of_gcd 75 189 264 3 25 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 74 189 264 (Polychromatic418967fa.accept_13_9_7_4_1_953 74 189 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 189 264
  (Polychromatic418967fa.accept_10_3_9_4_1_960 73 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 189 264 3 24 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 189 264 (Polychromatic418967fa.accept_13_6_7_4_1_2264 71 189 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 189 264
  (Polychromatic418967fa.accept_18_16_9_12_1_1182 70 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 69 189 264 3 23 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 68 189 264 (Polychromatic418967fa.accept_10_8_9_4_1_961 68 189 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 189 264
  (Polychromatic418967fa.accept_16_3_13_8_1_1594 67 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 189 264 3 22 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 189 264 (Polychromatic418967fa.accept_10_5_9_4_1_1420 65 189 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 189 264
  (Polychromatic418967fa.accept_13_12_7_4_1_3124 64 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 189 264 3 21 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 189 264 (Polychromatic418967fa.accept_13_10_7_4_1_2262 62 189 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 189 264
  (Polychromatic418967fa.accept_13_9_7_4_1_953 61 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 189 264 3 20 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 189 264 (Polychromatic418967fa.accept_16_11_13_8_1_1578 59 189 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 189 264
  (Polychromatic418967fa.accept_10_8_9_4_1_961 58 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 189 264 3 19 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 189 264 (Polychromatic418967fa.accept_23_10_5_11_1_14502 56 189 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 189 264
  (Polychromatic418967fa.accept_10_5_9_4_1_1420 55 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 189 264 3 18 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 189 264 (Polychromatic418967fa.accept_10_3_9_4_1_960 53 189 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 189 264
  (Polychromatic418967fa.accept_16_4_13_8_1_3424 52 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 189 264 3 17 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 189 264 (Polychromatic418967fa.accept_13_11_7_4_1_1561 50 189 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 189 264
  (Polychromatic418967fa.accept_13_10_7_4_1_2262 49 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 189 264 3 16 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 189 264 (Polychromatic418967fa.accept_14_5_7_12_1_4006 47 189 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 189 264
  (Polychromatic418967fa.accept_18_10_9_12_1_3259 46 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 45 189 264 3 15 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 44 189 264 (Polychromatic418967fa.accept_14_2_7_12_1_1485 44 189 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 189 264
  (Polychromatic418967fa.accept_10_3_9_4_1_960 43 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 189 264 3 14 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 189 264 (Polychromatic418967fa.accept_17_7_2_9_1_6396 41 189 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 189 264
  (Polychromatic418967fa.accept_18_4_9_12_1_1175 40 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 189 264 3 13 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 189 264 (Polychromatic418967fa.accept_10_8_9_4_1_961 38 189 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 189 264
  (Polychromatic418967fa.accept_13_11_7_4_1_1561 37 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 189 264 3 12 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 189 264 (Polychromatic418967fa.accept_10_5_9_4_1_1420 35 189 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 189 264
  (Polychromatic418967fa.accept_18_16_9_12_1_1182 34 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 33 189 264 3 11 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 32 189 264 (Polychromatic418967fa.accept_13_6_7_4_1_2264 32 189 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 189 264
  (Polychromatic418967fa.accept_19_12_18_17_1_8075 31 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 30 189 264 3 10 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 189 264 (Polychromatic418967fa.accept_13_3_7_4_1_435 29 189 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 189 264
  (Polychromatic418967fa.accept_10_8_9_4_1_961 28 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 189 264 3 9 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 189 264 (Polychromatic418967fa.accept_19_7_18_17_1_663 26 189 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 189 264 (Polychromatic418967fa.accept_10_5_9_4_1_1420 25 189
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 189 264 3 8 63 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 189 264
  (Polychromatic418967fa.accept_10_3_9_4_1_960 23 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 189 264 (Polychromatic418967fa.accept_13_9_7_4_1_953 22 189 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 189 264 3 7 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 189 264 (Polychromatic418967fa.accept_16_4_13_8_1_3424
  20 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 189 264
  (Polychromatic418967fa.accept_13_6_7_4_1_2264 19 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 189 264 3 6 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 189 264 (Polychromatic418967fa.accept_18_17_9_12_1_2160 17 189 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 189 264 (Polychromatic418967fa.accept_13_3_7_4_1_435
  16 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 189 264 3 5 63 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 189 264
  (Polychromatic418967fa.accept_20_14_9_4_1_7517 14 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 189 264 (Polychromatic418967fa.accept_10_3_9_4_1_960 13 189 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 189 264 3 4 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 189 264 (Polychromatic418967fa.accept_13_11_7_4_1_1561
  11 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 189 264
  (Polychromatic418967fa.accept_13_10_7_4_1_2262 10 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 189 264 3 3 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 189 264 (Polychromatic418967fa.accept_10_8_9_4_1_961 8 189 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 189 264 (Polychromatic418967fa.accept_17_7_2_9_1_6396 7 189 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 189 264 3 2 63 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 189 264
  (Polychromatic418967fa.accept_10_5_9_4_1_1420 5 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 189 264 (Polychromatic418967fa.accept_16_4_13_8_1_3424 4 189 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 189 264 3 1 63 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 189 264 (Polychromatic418967fa.accept_14_2_7_12_1_1485 2 189 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 189 264
  (Polychromatic418967fa.accept_19_1_18_17_1_14761 1 189 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 189 264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  77 188 264 (Eq.refl Bool.true) (allA_succ_of_gcd 76 188 264 4 19 47 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 188 264 (Polychromatic418967fa.accept_13_10_6_4_1_1583
  75 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 188 264 2 37 94 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 188 264
  (accept_3_4 73 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 188 264 4 18 47 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 188 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 71 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 188 264 2 35 94 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 188 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 69 188 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 188 264 4 17 47 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 188 264 (accept_3_4 67 188 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 188 264 2 33 94 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 188 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 65
  188 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 188 264 4 16 47 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 188 264
  (Polychromatic418967fa.accept_13_11_6_4_1_3121 63 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 188 264 2 31 94 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 188 264 (accept_3_4 61 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 188 264 4 15 47 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 188 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 59 188 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 188 264 2 29 94 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 188 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 57 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 188 264 4 14 47 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 188 264 (accept_3_4 55 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 188 264 2 27 94 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 188 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 53 188 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 188 264 4 13 47 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 188 264
  (Polychromatic418967fa.accept_9_6_8_3_1_183 51 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 188 264 2 25 94 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 188 264 (accept_3_4 49 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 188 264 4 12 47 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 188 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 47 188 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 188 264 2 23 94 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 188 264
  (Polychromatic418967fa.accept_16_13_12_8_1_2451 45 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 44 188 264 4 11 47 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 43 188 264 (accept_3_4 43 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 188 264 2 21 94 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 188 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 41 188 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 188 264 4 10 47 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 188 264
  (Polychromatic418967fa.accept_7_4_6_5_1_141 39 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 188 264 2 19 94 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 188 264 (accept_3_4 37 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 188 264 4 9 47 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 188 264 (Polychromatic418967fa.accept_13_9_6_4_1_2243 35 188 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 188 264 2 17 94 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 188 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 33
  188 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 188 264 4 8 47 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 188 264 (accept_3_4 31
  188 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 188 264 2 15 94 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 188 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 29 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 188 264 4 7 47 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 188 264 (Polychromatic418967fa.accept_14_13_6_12_1_3126 27 188 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 188 264 2 13 94 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 188 264 (accept_3_4 25 188 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 188 264 4 6 47 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 188 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 23
  188 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 188 264 2 11 94 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 188 264
  (Polychromatic418967fa.accept_16_5_12_8_1_2521 21 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 188 264 4 5 47 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 188 264 (accept_3_4 19 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18
  188 264 2 9 94 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 188 264 (Polychromatic418967fa.accept_15_2_8_9_1_4294 17 188 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 188 264 4 4 47 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 188 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 15
  188 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 188 264 2 7 94 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 188 264 (accept_3_4 13
  188 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 188 264 4 3 47 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 188 264
  (Polychromatic418967fa.accept_7_4_6_5_1_141 11 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 188 264 2 5 94 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 188 264 (Polychromatic418967fa.accept_10_9_8_4_1_970 9 188 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 188 264 4 2 47 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 188 264 (accept_3_4 7 188 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 6 188 264 2 3 94 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 188 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 5 188 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 188 264 4 1 47 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 188 264
  (Polychromatic418967fa.accept_15_3_8_9_1_795 3 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 188 264 2 1 94 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 188 264 (accept_3_4 1 188 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 188
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 78 187 264 (Eq.refl
  Bool.true) (allA_succ_of_gcd 77 187 264 11 7 17 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 76 187 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 76 187 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 187 264
  (Polychromatic418967fa.accept_13_10_5_4_1_3107 75 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 187 264 (accept_3_5 74 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 187 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 73 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 187 264 (Polychromatic418967fa.accept_10_2_7_4_1_967 72 187 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 187 264 (accept_3_5 71 187 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 187 264 (Polychromatic418967fa.accept_19_13_16_17_1_5140 70
  187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 187 264
  (Polychromatic418967fa.accept_9_6_7_3_1_436 69 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 187 264 (accept_3_5 68 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 187 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 67 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 66 187 264 11 6 17 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 65 187 264 (accept_3_5 65 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 187 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 64 187 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 187 264 (Polychromatic418967fa.accept_10_3_7_4_1_584 63 187
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 187 264 (accept_3_5 62 187
  264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 187 264
  (Polychromatic418967fa.accept_10_1_7_4_1_968 61 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 187 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 60 187 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 187 264 (accept_3_5 59 187 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 187 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 58 187 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 187 264
  (Polychromatic418967fa.accept_18_3_7_12_1_1196 57 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 187 264 (accept_3_5 56 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 55
  187 264 11 5 17 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 54 187 264 (Polychromatic418967fa.accept_13_2_5_4_1_3926 54 187 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 187 264 (accept_3_5 53 187 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 187 264 (Polychromatic418967fa.accept_10_2_7_4_1_967 52 187 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 187 264
  (Polychromatic418967fa.accept_9_6_7_3_1_436 51 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 187 264 (accept_3_5 50 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 187 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 49 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 187 264 (Polychromatic418967fa.accept_13_9_5_4_1_1591 48 187 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 187 264 (accept_3_5 47 187 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 187 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 46 187 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 187 264
  (Polychromatic418967fa.accept_13_6_5_4_1_3924 45 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 187 264 11 4 17 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 187 264 (Polychromatic418967fa.accept_10_3_7_4_1_584 43 187 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 187 264 (Polychromatic418967fa.accept_9_6_7_3_1_436
  42 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 187 264 (accept_3_5 41
  187 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 187 264
  (Polychromatic418967fa.accept_9_4_7_3_1_43 40 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 187 264 (Polychromatic418967fa.accept_18_3_7_12_1_1196 39 187 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 187 264 (accept_3_5 38 187 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 187 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 37 187 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 187 264
  (Polychromatic418967fa.accept_13_10_5_4_1_3107 36 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 187 264 (accept_3_5 35 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 187 264 (Polychromatic418967fa.accept_25_9_12_14_1_10949 34 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 33 187 264 11 3 17 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 187 264 (accept_3_5 32 187 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 187 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 31 187 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 187 264
  (Polychromatic418967fa.accept_21_9_19_12_1_10140 30 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 187 264 (accept_3_5 29 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 187 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 28 187 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 187 264 (Polychromatic418967fa.accept_13_1_5_4_1_463 27 187
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 187 264 (accept_3_5 26 187
  264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 187 264
  (Polychromatic418967fa.accept_13_12_5_4_1_3133 25 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 187 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 24 187 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 187 264 (accept_3_5 23 187 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 22 187 264 11 2 17 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 21 187 264 (Polychromatic418967fa.accept_10_1_7_4_1_968 21 187 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 187 264 (accept_3_5 20 187 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 187 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 19 187 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 187 264
  (Polychromatic418967fa.accept_19_18_16_17_1_2626 18 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 187 264 (accept_3_5 17 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 187 264 (Polychromatic418967fa.accept_15_1_7_9_1_20 16 187 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 187 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 15 187 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 187 264 (accept_3_5 14 187 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 187 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 13
  187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 187 264
  (Polychromatic418967fa.accept_10_2_7_4_1_967 12 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 11 187 264 11 1 17 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 10 187 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 10 187 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 187 264 (Polychromatic418967fa.accept_13_9_5_4_1_1591
  9 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 187 264 (accept_3_5 8
  187 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 187 264
  (Polychromatic418967fa.accept_14_7_5_12_1_1439 7 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 187 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 6 187 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 187 264 (accept_3_5 5 187 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 187 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 4 187 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 187 264 (Polychromatic418967fa.accept_10_3_7_4_1_584 3
  187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 187 264 (accept_3_5 2 187
  264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 187 264 (Polychromatic418967fa.accept_9_1_7_3_1_41
  1 187 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 187
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 79 186 264 (Eq.refl
  Bool.true) (allA_succ_of_gcd 78 186 264 6 13 31 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 77 186 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 77 186 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 186 264 2 38 93 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 186 264 3 25 62 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 186 264 2 37 93 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 186 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 73 186 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 186 264 6 12 31 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 186 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 71 186 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 186 264 2 35 93 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 186 264 3 23 62 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 186 264 2 34 93 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 186 264
  (Polychromatic418967fa.accept_9_4_6_3_1_179 67 186 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 186 264 6 11 31 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 186 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 65 186 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 186 264 2 32 93 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 186 264 3 21 62 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 186 264 2 31 93 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 186 264
  (Polychromatic418967fa.accept_9_7_6_3_1_456 61 186 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 186 264 6 10 31 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 186 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 59 186 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 186 264 2 29 93 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 186 264 3 19 62 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 186 264 2 28 93 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 186 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 55 186 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 186 264 6 9 31 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 186 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 53 186 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 186 264 2 26 93 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 186 264 3 17 62 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 186 264 2 25 93 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 186 264
  (Polychromatic418967fa.accept_9_4_6_3_1_179 49 186 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 186 264 6 8 31 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 186 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 47 186 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 186 264 2 23 93 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 186 264 3 15 62 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 186 264 2 22 93 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 186 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 43 186 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 186 264 6 7 31 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 186 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 41 186 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 186 264 2 20 93 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 186 264 3 13 62 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 186 264 2 19 93 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 186 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 37 186 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 186 264 6 6 31 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 186 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 35 186 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 186 264 2 17 93 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 186 264 3 11 62 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 186 264 2 16 93 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 186 264
  (Polychromatic418967fa.accept_9_4_6_3_1_179 31 186 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 186 264 6 5 31 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 186 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 29 186 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 186 264 2 14 93 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 186 264 3 9 62 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 186 264 2 13 93 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 186 264
  (Polychromatic418967fa.accept_9_7_6_3_1_456 25 186 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 186 264 6 4 31 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 186 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 23 186 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 186 264 2 11 93 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 186 264 3 7 62 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 186 264 2 10 93 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 186 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 19 186 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 186 264 6 3 31 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 186 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 17 186 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 186 264 2 8 93 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 186 264 3 5 62 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 186 264 2 7 93 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 186 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 13 186 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 186 264 6 2 31 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 186 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 11 186 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 186 264 2 5 93 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 186 264 3 3 62 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 186 264 2 4 93 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 186 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 7
  186 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 186 264 6 1 31 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 186 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 5 186 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 4 186 264 2 2 93 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 3 186 264 3 1 62 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 2 186 264 2 1 93 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 186 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 1 186 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 186
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 80 185 264 (Eq.refl
  Bool.true) (allA_succ_of_accept 79 185 264 (accept_3_4 79 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 185 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 78 185 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 185 264 (Polychromatic418967fa.accept_13_12_3_4_1_928 77 185
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 185 264 (accept_3_4 76 185
  264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 185 264
  (Polychromatic418967fa.accept_14_5_3_12_1_324 75 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 185 264 (Polychromatic418967fa.accept_9_2_5_3_1_37 74 185 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 185 264 (accept_3_4 73 185 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 185 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 72 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 185 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 71
  185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 185 264 (accept_3_4 70
  185 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 185 264
  (Polychromatic418967fa.accept_9_6_5_3_1_205 69 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 185 264 (Polychromatic418967fa.accept_16_4_9_8_1_2509 68 185 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 185 264 (accept_3_4 67 185 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 185 264 (Polychromatic418967fa.accept_10_6_5_4_1_571 66 185 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 185 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 65 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 185 264 (accept_3_4 64 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 185 264 (Polychromatic418967fa.accept_15_3_5_9_1_764 63 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 185 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 62 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 185 264 (accept_3_4 61 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 185 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 60 185 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 185 264
  (Polychromatic418967fa.accept_10_9_5_4_1_966 59 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 185 264 (accept_3_4 58 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 185 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 57 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 185 264 (Polychromatic418967fa.accept_9_2_5_3_1_37 56 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 185 264 (accept_3_4 55 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 185 264 (Polychromatic418967fa.accept_19_16_14_17_1_3863 54 185 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 185 264
  (Polychromatic418967fa.accept_9_8_5_3_1_777 53 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 185 264 (accept_3_4 52 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 185 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 51 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 185 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 50 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 185 264 (accept_3_4 49 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 185 264 (Polychromatic418967fa.accept_15_3_5_9_1_764 48 185 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 185 264
  (Polychromatic418967fa.accept_9_2_5_3_1_37 47 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 185 264 (accept_3_4 46 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 185 264 (Polychromatic418967fa.accept_18_9_5_12_1_9813 45 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 185 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 44 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 185 264 (accept_3_4 43 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 185 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 42 185 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 185 264
  (Polychromatic418967fa.accept_10_1_5_4_1_276 41 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 185 264 (accept_3_4 40 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 185 264 (Polychromatic418967fa.accept_10_9_5_4_1_966 39 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 185 264 (Polychromatic418967fa.accept_9_2_5_3_1_37 38 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 185 264 (accept_3_4 37 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 185 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 36 185 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 185 264
  (Polychromatic418967fa.accept_9_8_5_3_1_777 35 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 185 264 (accept_3_4 34 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 185 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 33 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 185 264 (Polychromatic418967fa.accept_26_6_3_4_1_16165 32 185 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 185 264 (accept_3_4 31 185 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 185 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 30 185 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 185 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 29 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 185 264 (accept_3_4 28 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 185 264 (Polychromatic418967fa.accept_13_1_3_4_1_925 27 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 185 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 26 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 185 264 (accept_3_4 25 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 185 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 24 185 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 185 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 23 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 185 264 (accept_3_4 22 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 185 264 (Polychromatic418967fa.accept_10_1_5_4_1_276 21 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 185 264 (Polychromatic418967fa.accept_9_2_5_3_1_37 20 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 185 264 (accept_3_4 19 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 185 264 (Polychromatic418967fa.accept_15_3_5_9_1_764 18 185 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 185 264
  (Polychromatic418967fa.accept_9_8_5_3_1_777 17 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 185 264 (accept_3_4 16 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 185 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 15 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 185 264 (Polychromatic418967fa.accept_13_1_3_4_1_925 14 185 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 185 264 (accept_3_4 13 185 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 185 264 (Polychromatic418967fa.accept_13_12_3_4_1_928 12 185
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 185 264
  (Polychromatic418967fa.accept_9_2_5_3_1_37 11 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 185 264 (accept_3_4 10 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  185 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 9 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 185 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 8 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 185 264 (accept_3_4 7 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 185 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 6 185 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 185 264
  (Polychromatic418967fa.accept_14_5_3_12_1_324 5 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 185 264 (accept_3_4 4 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  185 264 (Polychromatic418967fa.accept_15_3_5_9_1_764 3 185 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 185 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 2 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 185 264 (accept_3_4 1 185 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 185 264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 81 184 264 (Eq.refl Bool.true) (allA_succ_of_gcd 80 184 264 8 10 23 33 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 184 264
  (Polychromatic418967fa.accept_9_7_4_3_1_204 79 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 184 264 2 39 92 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 184 264 (accept_3_5 77 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 184 264 4 19 46 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 184 264 (Polychromatic418967fa.accept_19_18_13_17_1_9517 75 184 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 184 264 2 37 92 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 184 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 73 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 184 264 8 9 23 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 184 264 (accept_3_5 71 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70
  184 264 2 35 92 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 69 184 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 69 184 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 184 264 4 17 46 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 184 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 67
  184 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 184 264 2 33 92 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 184 264 (accept_3_5 65
  184 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 184 264 8 8 23 33 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 184 264
  (Polychromatic418967fa.accept_13_11_2_4_1_1590 63 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 184 264 2 31 92 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 184 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 61 184 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 184 264 4 15 46 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 184 264 (accept_3_5 59 184 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 184 264 2 29 92 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 184 264 (Polychromatic418967fa.accept_13_5_2_4_1_3955
  57 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 184 264 8 7 23 33
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 184 264
  (Polychromatic418967fa.accept_9_1_4_3_1_201 55 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 184 264 2 27 92 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 184 264 (accept_3_5 53 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 184 264 4 13 46 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 184 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 51 184 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 184 264 2 25 92 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 184 264
  (Polychromatic418967fa.accept_14_7_2_12_1_1430 49 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 184 264 8 6 23 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 184 264 (accept_3_5 47 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46
  184 264 2 23 92 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 45 184 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 45 184 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 184 264 4 11 46 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 184 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 43
  184 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 184 264 2 21 92 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 184 264 (accept_3_5 41
  184 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 184 264 8 5 23 33 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 184 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 39 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 184 264 2 19 92 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 184 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 37 184 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 184 264 4 9 46 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 184 264 (accept_3_5 35 184 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 184 264 2 17 92 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 184 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 33
  184 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 184 264 8 4 23 33 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 184 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 31 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 184 264 2 15 92 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 184 264 (accept_3_5 29 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 184 264 4 7 46 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 184 264 (Polychromatic418967fa.accept_15_12_4_9_1_3204 27 184 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 184 264 2 13 92 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 184 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 25
  184 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 184 264 8 3 23 33 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 184 264 (accept_3_5 23
  184 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 184 264 2 11 92 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 184 264
  (Polychromatic418967fa.accept_14_7_2_12_1_1430 21 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 184 264 4 5 46 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 184 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 19 184 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 184 264 2 9 92 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 184 264 (accept_3_5 17 184 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 16 184 264 8 2 23 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 184 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 15 184 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 184 264 2 7 92 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 184 264
  (Polychromatic418967fa.accept_15_13_4_9_1_2283 13 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 184 264 4 3 46 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 184 264 (accept_3_5 11 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10
  184 264 2 5 92 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 9 184 264 (Polychromatic418967fa.accept_18_9_4_12_1_3209 9 184 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 184 264 8 1 23 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 184 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 7 184 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 184 264 2 3 92 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 184 264 (accept_3_5 5
  184 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 184 264 4 1 46 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 184 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 3 184 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 184 264 2 1 92 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 184 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 1 184 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 184
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 82 183 264 (Eq.refl
  Bool.true) (allA_succ_of_gcd 81 183 264 3 27 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 80 183 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 80 183 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 183 264
  (Polychromatic418967fa.accept_10_9_3_4_1_985 79 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 183 264 3 26 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 183 264 (Polychromatic418967fa.accept_10_7_3_4_1_978 77 183 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 183 264 (Polychromatic418967fa.accept_7_6_1_5_1_322
  76 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 183 264 3 25 61 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 183 264
  (Polychromatic418967fa.accept_7_4_1_5_1_540 74 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 183 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 73 183 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 183 264 3 24 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 183 264
  (Polychromatic418967fa.accept_19_14_12_17_1_5196 71 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 183 264 (Polychromatic418967fa.accept_13_5_1_4_1_3966 70 183 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 183 264 3 23 61 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 183 264
  (Polychromatic418967fa.accept_13_3_1_4_1_945 68 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 183 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 67 183 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 183 264 3 22 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 183 264 (Polychromatic418967fa.accept_15_5_3_9_1_283
  65 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 183 264
  (Polychromatic418967fa.accept_21_1_15_12_1_4007 64 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 63 183 264 3 21 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 62 183 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 62 183 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 183 264
  (Polychromatic418967fa.accept_17_10_13_9_1_3913 61 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 60 183 264 3 20 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 59 183 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 59 183 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 183 264
  (Polychromatic418967fa.accept_15_13_3_9_1_1482 58 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 183 264 3 19 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 183 264 (Polychromatic418967fa.accept_17_5_13_9_1_9018 56 183 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 183 264
  (Polychromatic418967fa.accept_7_6_1_5_1_322 55 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 183 264 3 18 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 183 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 53 183 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 183 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 52
  183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 183 264 3 17 61 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 183 264
  (Polychromatic418967fa.accept_15_5_3_9_1_283 50 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 183 264 (Polychromatic418967fa.accept_10_9_3_4_1_985 49 183 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 183 264 3 16 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 183 264 (Polychromatic418967fa.accept_10_7_3_4_1_978
  47 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 183 264
  (Polychromatic418967fa.accept_7_4_1_5_1_540 46 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 183 264 3 15 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 183 264 (Polychromatic418967fa.accept_13_5_1_4_1_3966 44 183 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 183 264
  (Polychromatic418967fa.accept_15_13_3_9_1_1482 43 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 183 264 3 14 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 183 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 41 183 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 183 264
  (Polychromatic418967fa.accept_15_10_3_9_1_3285 40 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 183 264 3 13 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 183 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 38 183 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 183 264 (Polychromatic418967fa.accept_10_7_3_4_1_978
  37 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 183 264 3 12 61 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 183 264
  (Polychromatic418967fa.accept_15_5_3_9_1_283 35 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 183 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 34 183 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 183 264 3 11 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 183 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 32
  183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 183 264
  (Polychromatic418967fa.accept_7_3_1_5_1_44 31 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 183 264 3 10 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 183 264 (Polychromatic418967fa.accept_10_9_3_4_1_985 29 183 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 183 264
  (Polychromatic418967fa.accept_15_13_3_9_1_1482 28 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 183 264 3 9 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 183 264 (Polychromatic418967fa.accept_18_8_3_12_1_3247 26 183 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 183 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 25 183 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 183 264 3 8 61 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 183 264
  (Polychromatic418967fa.accept_13_10_1_4_1_3103 23 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 183 264 (Polychromatic418967fa.accept_17_5_13_9_1_9018 22 183 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 183 264 3 7 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 183 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 20
  183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 183 264
  (Polychromatic418967fa.accept_10_9_3_4_1_985 19 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 183 264 3 6 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 183 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 17 183 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 183 264 (Polychromatic418967fa.accept_13_3_1_4_1_945 16 183
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 183 264 3 5 61 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 183 264
  (Polychromatic418967fa.accept_18_14_3_12_1_3249 14 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 183 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 13 183 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 183 264 3 4 61 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 183 264
  (Polychromatic418967fa.accept_7_4_1_5_1_540 11 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 183 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 10 183 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 183 264 3 3 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 183 264 (Polychromatic418967fa.accept_15_8_3_9_1_4220 8 183 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 183 264
  (Polychromatic418967fa.accept_10_7_3_4_1_978 7 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 183 264 3 2 61 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 183 264 (Polychromatic418967fa.accept_13_5_1_4_1_3966 5 183 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 183 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 4 183 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 183 264 3 1 61 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 183 264
  (Polychromatic418967fa.accept_18_2_3_12_1_1155 2 183 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 183 264 (Polychromatic418967fa.accept_16_1_7_8_1_3422 1 183 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 183
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 83 182 264 (Eq.refl
  Bool.true) (allA_succ_of_gcd 82 182 264 2 41 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 81 182 264 (Polychromatic418967fa.accept_19_5_11_17_1_6536 81 182 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 182 264 2 40 91 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 182 264 (accept_3_4 79
  182 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 182 264 2 39 91 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 182 264
  (Polychromatic418967fa.accept_9_5_2_3_1_194 77 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 182 264 2 38 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 182 264 (Polychromatic418967fa.accept_18_3_2_12_1_5751 75 182 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 182 264 2 37 91 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 182 264 (accept_3_4 73 182 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 182 264 2 36 91 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 182 264
  (Polychromatic418967fa.accept_9_8_2_3_1_447 71 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 182 264 2 35 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 182 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 69 182 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 182 264 2 34 91 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 182 264 (accept_3_4 67 182 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 182 264 2 33 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 182 264
  (Polychromatic418967fa.accept_17_14_12_9_1_2774 65 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 64 182 264 2 32 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 63 182 264 (Polychromatic418967fa.accept_19_6_11_17_1_2611 63 182 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 182 264 2 31 91 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 182 264 (accept_3_4 61
  182 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 182 264 2 30 91 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 182 264
  (Polychromatic418967fa.accept_9_5_2_3_1_194 59 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 182 264 2 29 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 182 264 (Polychromatic418967fa.accept_10_7_2_4_1_569 57 182 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 182 264 2 28 91 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 182 264 (accept_3_4 55 182 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 182 264 2 27 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 182 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 53
  182 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 182 264 2 26 91 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 182 264
  (Polychromatic418967fa.accept_9_6_2_3_1_771 51 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 182 264 2 25 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 182 264 (accept_3_4 49 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 182 264 2 24 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 182 264 (Polychromatic418967fa.accept_10_7_2_4_1_569 47 182 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 182 264 2 23 91 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 182 264
  (Polychromatic418967fa.accept_20_5_2_4_1_7655 45 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 182 264 2 22 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 182 264 (accept_3_4 43 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 182 264 2 21 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 182 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 41 182 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 182 264 2 20 91 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 182 264
  (Polychromatic418967fa.accept_17_5_12_9_1_10091 39 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 38 182 264 2 19 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 37 182 264 (accept_3_4 37 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 182 264 2 18 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 182 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 35 182 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 182 264 2 17 91 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 182 264
  (Polychromatic418967fa.accept_9_6_2_3_1_771 33 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 182 264 2 16 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 182 264 (accept_3_4 31 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 182 264 2 15 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 182 264 (Polychromatic418967fa.accept_20_9_2_4_1_9093 29 182 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 182 264 2 14 91 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 182 264
  (Polychromatic418967fa.accept_10_7_2_4_1_569 27 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 182 264 2 13 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 182 264 (accept_3_4 25 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 182 264 2 12 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 182 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 23 182 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 182 264 2 11 91 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 182 264
  (Polychromatic418967fa.accept_17_4_12_9_1_6379 21 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 182 264 2 10 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 182 264 (accept_3_4 19 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 182 264 2 9 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 182 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 17 182 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 182 264 2 8 91 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 182 264
  (Polychromatic418967fa.accept_9_6_2_3_1_771 15 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 182 264 2 7 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 182 264 (accept_3_4 13 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 182 264 2 6 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 182 264 (Polychromatic418967fa.accept_15_11_2_9_1_1480 11 182 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 182 264 2 5 91 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 182 264
  (Polychromatic418967fa.accept_19_9_11_17_1_9445 9 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 182 264 2 4 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 182 264 (accept_3_4 7 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 182
  264 2 3 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  182 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 5 182 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 182 264 2 2 91 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 182 264 (Polychromatic418967fa.accept_18_3_2_12_1_5751 3 182 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 182 264 2 1 91 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 182 264 (accept_3_4 1 182 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 182
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 84 181 264 (Eq.refl
  Bool.true) (allA_succ_of_accept 83 181 264 (accept_3_5 83 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 181 264 (Polychromatic418967fa.accept_15_7_1_9_1_1500 82 181 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 181 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 81 181 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 181 264 (accept_3_5 80 181 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 181 264 (Polychromatic418967fa.accept_9_7_1_3_1_443
  79 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 181 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 78 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 181 264 (accept_3_5 77 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 181 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 76 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 181 264 (Polychromatic418967fa.accept_10_5_1_4_1_1444 75 181 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 181 264 (accept_3_5 74 181 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 181 264 (Polychromatic418967fa.accept_13_8_12_4_1_4858 73 181
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 181 264
  (Polychromatic418967fa.accept_13_7_12_4_1_450 72 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 181 264 (accept_3_5 71 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 181 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 70 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 181 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 69 181 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 181 264 (accept_3_5 68 181 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 181 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 67 181 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 181 264
  (Polychromatic418967fa.accept_15_6_1_9_1_1476 66 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 181 264 (accept_3_5 65 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 181 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 64 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 181 264 (Polychromatic418967fa.accept_13_11_12_4_1_3945 63 181 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 181 264 (accept_3_5 62 181 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 181 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 61 181 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 181 264
  (Polychromatic418967fa.accept_7_4_6_5_1_141 60 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 181 264 (accept_3_5 59 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 181 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 58 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 181 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 57 181 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 181 264 (accept_3_5 56 181 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 181 264 (Polychromatic418967fa.accept_10_5_1_4_1_1444 55 181 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 181 264
  (Polychromatic418967fa.accept_13_2_12_4_1_943 54 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 181 264 (accept_3_5 53 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 181 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 52 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 181 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 51 181 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 181 264 (accept_3_5 50 181 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 181 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 49 181 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 181 264
  (Polychromatic418967fa.accept_14_6_13_12_1_810 48 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 181 264 (accept_3_5 47 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 181 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 46 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 181 264 (Polychromatic418967fa.accept_10_5_1_4_1_1444 45 181 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 181 264 (accept_3_5 44 181 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 181 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 43 181 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 181 264
  (Polychromatic418967fa.accept_9_6_1_3_1_191 42 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 181 264 (accept_3_5 41 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 181 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 40 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 181 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 39 181 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 181 264 (accept_3_5 38 181 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 181 264 (Polychromatic418967fa.accept_10_7_1_4_1_1447 37 181 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 181 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 36 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 181 264 (accept_3_5 35 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 181 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 34 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 181 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 33 181 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 181 264 (accept_3_5 32 181 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 181 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 31 181 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 181 264
  (Polychromatic418967fa.accept_20_10_1_4_1_11933 30 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 181 264 (accept_3_5 29 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 181 264 (Polychromatic418967fa.accept_13_2_12_4_1_943 28 181 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 181 264 (Polychromatic418967fa.accept_10_7_1_4_1_1447 27 181
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 181 264 (accept_3_5 26 181
  264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 181 264
  (Polychromatic418967fa.accept_7_4_6_5_1_141 25 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 181 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 24 181 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 181 264 (accept_3_5 23 181 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 181 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 22 181 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 181 264
  (Polychromatic418967fa.accept_13_8_12_4_1_4858 21 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 181 264 (accept_3_5 20 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 181 264 (Polychromatic418967fa.accept_16_3_5_8_1_4543 19 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 181 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 18 181 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 181 264 (accept_3_5 17 181 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 181 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 16 181 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 181 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 15 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 181 264 (accept_3_5 14 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 181 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 13 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 181 264 (Polychromatic418967fa.accept_16_12_5_8_1_2492 12 181 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 181 264 (accept_3_5 11 181 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 181 264 (Polychromatic418967fa.accept_15_10_1_9_1_5356 10 181
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 181 264
  (Polychromatic418967fa.accept_21_9_13_12_1_10185 9 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 181 264 (accept_3_5 8 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 181 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 7 181 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 181 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 6 181 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 181 264 (accept_3_5 5 181 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 181 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 4
  181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 181 264
  (Polychromatic418967fa.accept_13_3_12_4_1_110 3 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 181 264 (accept_3_5 2 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  181 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 1 181 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 181 264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 85 180 264 (Eq.refl Bool.true) (allA_succ_of_gcd 84 180 264 12 7 15 22 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 180 264
  (Polychromatic418967fa.accept_16_3_4_8_1_3450 83 180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 180 264 2 41 90 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 81 180 264 3 27 60 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 80 180 264 4 20 45 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 180 264 (Polychromatic418967fa.accept_16_15_4_8_1_1562 79 180
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 180 264 6 13 30 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 180 264
  (Polychromatic418967fa.accept_13_12_11_4_1_3111 77 180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 76 180 264 4 19 45 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 75 180 264 3 25 60 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 180 264 2 37 90 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 180 264 (Polychromatic418967fa.accept_13_8_11_4_1_1553
  73 180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 180 264 12 6 15 22
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 180 264
  (Polychromatic418967fa.accept_13_6_11_4_1_938 71 180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 180 264 2 35 90 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 69 180 264 3 23 60 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 68 180 264 4 17 45 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 180 264 (Polychromatic418967fa.accept_13_2_11_4_1_445 67 180
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 180 264 6 11 30 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 180 264
  (Polychromatic418967fa.accept_16_1_4_8_1_3434 65 180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 180 264 4 16 45 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 63 180 264 3 21 60 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 62 180 264 2 31 90 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 180 264 (Polychromatic418967fa.accept_16_13_4_8_1_4557 61 180
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 180 264 12 5 15 22 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 180 264
  (Polychromatic418967fa.accept_13_7_11_4_1_2247 59 180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 180 264 2 29 90 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 57 180 264 3 19 60 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 56 180 264 4 14 45 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 180 264 (Polychromatic418967fa.accept_16_7_4_8_1_2487 55 180
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 180 264 6 9 30 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 180 264
  (Polychromatic418967fa.accept_16_5_4_8_1_1560 53 180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 180 264 4 13 45 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 51 180 264 3 17 60 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 50 180 264 2 25 90 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 180 264 (Polychromatic418967fa.accept_13_10_11_4_1_2248 49 180
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 180 264 12 4 15 22 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 180 264
  (Polychromatic418967fa.accept_13_8_11_4_1_1553 47 180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 180 264 2 23 90 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 45 180 264 3 15 60 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 44 180 264 4 11 45 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 180 264 (Polychromatic418967fa.accept_16_11_4_8_1_3435 43 180
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 180 264 6 7 30 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 180 264
  (Polychromatic418967fa.accept_13_2_11_4_1_445 41 180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 180 264 4 10 45 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 39 180 264 3 13 60 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 38 180 264 2 19 90 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 180 264 (Polychromatic418967fa.accept_16_5_4_8_1_1560 37 180
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 180 264 12 3 15 22 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 180 264
  (Polychromatic418967fa.accept_16_3_4_8_1_3450 35 180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 180 264 2 17 90 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 33 180 264 3 11 60 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 32 180 264 4 8 45 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 31 180 264 (Polychromatic418967fa.accept_16_15_4_8_1_1562 31 180 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 180 264 6 5 30 44 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 180 264
  (Polychromatic418967fa.accept_16_13_4_8_1_4557 29 180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 180 264 4 7 45 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 27 180 264 3 9 60 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 26 180 264 2 13 90 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 180 264 (Polychromatic418967fa.accept_13_12_11_4_1_3111 25 180 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 180 264 12 2 15 22 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 180 264
  (Polychromatic418967fa.accept_13_10_11_4_1_2248 23 180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 22 180 264 2 11 90 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 21 180 264 3 7 60 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 20 180 264 4 5 45 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 19 180 264 (Polychromatic418967fa.accept_13_6_11_4_1_938 19 180 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 180 264 6 3 30 44 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 180 264
  (Polychromatic418967fa.accept_16_1_4_8_1_3434 17 180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 180 264 4 4 45 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 15 180 264 3 5 60 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 14 180 264 2 7 90 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 180 264 (Polychromatic418967fa.accept_16_13_4_8_1_4557 13 180 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 180 264 12 1 15 22 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 180 264
  (Polychromatic418967fa.accept_16_11_4_8_1_3435 11 180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 180 264 2 5 90 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 9 180 264 3 3 60 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 8 180 264 4 2 45 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 7 180 264 (Polychromatic418967fa.accept_13_7_11_4_1_2247 7 180 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 180 264 6 1 30 44 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 180 264 (Polychromatic418967fa.accept_16_5_4_8_1_1560 5
  180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 180 264 4 1 45 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 180 264 3 1 60 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 180 264 2 1 90 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 180 264
  (Polychromatic418967fa.accept_16_1_4_8_1_3434 1 180 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 180 264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 86
  179 264 (Eq.refl Bool.true) (allA_succ_of_accept 85 179 264 (accept_3_4 85 179 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 179 264 (Polychromatic418967fa.accept_13_6_10_4_1_957 84 179 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 179 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 83 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 179 264 (accept_3_4 82 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 179 264 (Polychromatic418967fa.accept_15_6_14_9_1_1471 81 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 179 264 (Polychromatic418967fa.accept_15_5_14_9_1_274 80 179 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 179 264 (accept_3_4 79 179 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 179 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 78 179 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 179 264
  (Polychromatic418967fa.accept_9_5_8_3_1_437 77 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 179 264 (accept_3_4 76 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 179 264 (Polychromatic418967fa.accept_10_5_9_4_1_1420 75 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 179 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 74 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 179 264 (accept_3_4 73 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 179 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 72 179 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 179 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 71 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 179 264 (accept_3_4 70 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 179 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 69 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 179 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 68 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 179 264 (accept_3_4 67 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 179 264 (Polychromatic418967fa.accept_13_1_10_4_1_954 66 179 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 179 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 65 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 179 264 (accept_3_4 64 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 179 264 (Polychromatic418967fa.accept_10_3_9_4_1_960 63 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 179 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 62 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 179 264 (accept_3_4 61 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 179 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 60 179 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 179 264
  (Polychromatic418967fa.accept_9_5_8_3_1_437 59 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 179 264 (accept_3_4 58 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 179 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 57 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 179 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 56 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 179 264 (accept_3_4 55 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 179 264 (Polychromatic418967fa.accept_19_16_8_17_1_5148 54 179 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 179 264
  (Polychromatic418967fa.accept_10_3_9_4_1_960 53 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 179 264 (accept_3_4 52 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 179 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 51 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 179 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 50 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 179 264 (accept_3_4 49 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 179 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 48 179 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 179 264
  (Polychromatic418967fa.accept_9_2_8_3_1_181 47 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 179 264 (accept_3_4 46 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 179 264 (Polychromatic418967fa.accept_10_5_9_4_1_1420 45 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 179 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 44 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 179 264 (accept_3_4 43 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 179 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 42 179 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 179 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 41 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 179 264 (accept_3_4 40 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 179 264 (Polychromatic418967fa.accept_21_18_11_12_1_7119 39 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 38 179 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 38 179 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 179 264 (accept_3_4 37 179 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 179 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 36 179 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 179 264
  (Polychromatic418967fa.accept_10_5_9_4_1_1420 35 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 179 264 (accept_3_4 34 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 179 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 33 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 179 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 32 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 179 264 (accept_3_4 31 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 179 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 30 179 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 179 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 29 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 179 264 (accept_3_4 28 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 179 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 27 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 179 264 (Polychromatic418967fa.accept_21_5_11_12_1_1479 26 179 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 179 264 (accept_3_4 25 179 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 179 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 24 179 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 179 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 23 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 179 264 (accept_3_4 22 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 179 264 (Polychromatic418967fa.accept_13_8_10_4_1_2270 21 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 179 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 20 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 179 264 (accept_3_4 19 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 179 264 (Polychromatic418967fa.accept_10_8_9_4_1_961 18 179 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 179 264
  (Polychromatic418967fa.accept_25_17_4_14_1_16108 17 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 179 264 (accept_3_4 16 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 179 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 15 179 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 179 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 14 179 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 179 264 (accept_3_4 13 179 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 179 264
  (Polychromatic418967fa.accept_15_12_14_9_1_778 12 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 179 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 11 179 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 179 264 (accept_3_4 10 179 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 179 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 9 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 179 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 8
  179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 179 264 (accept_3_4 7 179
  264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 179 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 6 179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 179 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 5 179 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 179 264 (accept_3_4 4 179 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 179 264 (Polychromatic418967fa.accept_10_3_9_4_1_960 3 179 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 179 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 2
  179 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 179 264 (accept_3_4 1 179
  264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 179
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 87 178 264
  (Eq.refl Bool.true) (allA_succ_of_gcd 86 178 264 2 43 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 178 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 85 178 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 178 264 2 42 89 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 178 264 (accept_3_5 83
  178 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 178 264 2 41 89 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 178 264
  (Polychromatic418967fa.accept_18_9_16_12_1_1143 81 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 80 178 264 2 40 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 79 178 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 79 178 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 178 264 2 39 89 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 178 264 (accept_3_5 77 178 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 178 264 2 38 89 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 178 264
  (Polychromatic418967fa.accept_14_5_10_12_1_1454 75 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 74 178 264 2 37 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 73 178 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 73 178 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 178 264 2 36 89 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 178 264 (accept_3_5 71 178 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 178 264 2 35 89 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 178 264
  (Polychromatic418967fa.accept_9_6_7_3_1_436 69 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 178 264 2 34 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 178 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 67 178 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 178 264 2 33 89 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 178 264 (accept_3_5 65 178 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 178 264 2 32 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 178 264 (Polychromatic418967fa.accept_15_3_13_9_1_3196
  63 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 178 264 2 31 89 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 178 264
  (Polychromatic418967fa.accept_14_5_10_12_1_1454 61 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 60 178 264 2 30 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 59 178 264 (accept_3_5 59 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 178 264 2 29 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 178 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 57 178 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 178 264 2 28 89 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 178 264
  (Polychromatic418967fa.accept_9_1_7_3_1_41 55 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 178 264 2 27 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 178 264 (accept_3_5 53 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 178 264 2 26 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 178 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 51 178 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 178 264 2 25 89 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 178 264
  (Polychromatic418967fa.accept_9_4_7_3_1_43 49 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 178 264 2 24 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 178 264 (accept_3_5 47 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 178 264 2 23 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 178 264 (Polychromatic418967fa.accept_13_6_9_4_1_2288 45 178 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 178 264 2 22 89 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 178 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 43 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 178 264 2 21 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 178 264 (accept_3_5 41 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 178 264 2 20 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 178 264 (Polychromatic418967fa.accept_10_9_8_4_1_970 39 178 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 178 264 2 19 89 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 178 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 37 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 178 264 2 18 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 178 264 (accept_3_5 35 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 178 264 2 17 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 178 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 33 178 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 178 264 2 16 89 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 178 264
  (Polychromatic418967fa.accept_9_4_7_3_1_43 31 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 178 264 2 15 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 178 264 (accept_3_5 29 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 178 264 2 14 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 27 178 264 (Polychromatic418967fa.accept_18_9_16_12_1_1143 27 178 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 178 264 2 13 89 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 178 264
  (Polychromatic418967fa.accept_26_25_22_4_1_16145 25 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 24 178 264 2 12 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 23 178 264 (accept_3_5 23 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 178 264 2 11 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 178 264 (Polychromatic418967fa.accept_13_8_9_4_1_1552 21 178 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 178 264 2 10 89 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 178 264
  (Polychromatic418967fa.accept_9_1_7_3_1_41 19 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 178 264 2 9 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 178 264 (accept_3_5 17 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 178 264 2 8 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 15 178 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 15 178 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 178 264 2 7 89 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 178 264
  (Polychromatic418967fa.accept_9_4_7_3_1_43 13 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 178 264 2 6 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 178 264 (accept_3_5 11 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 178 264 2 5 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 178 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 9 178 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 178 264 2 4 89 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 178 264
  (Polychromatic418967fa.accept_13_7_9_4_1_918 7 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 178 264 2 3 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 178 264 (accept_3_5 5 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 178
  264 2 2 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3
  178 264 (Polychromatic418967fa.accept_15_3_13_9_1_3196 3 178 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 2 178 264 2 1 89 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 1 178 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 1 178 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 178
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 88 177 264
  (Eq.refl Bool.true) (allA_succ_of_gcd 87 177 264 3 29 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 177 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 86 177 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 177 264
  (Polychromatic418967fa.accept_9_4_6_3_1_179 85 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 177 264 3 28 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 177 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 83 177 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 177 264 (Polychromatic418967fa.accept_9_1_6_3_1_177
  82 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 177 264 3 27 59 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 177 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 80 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 177 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 79 177 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 177 264 3 26 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 177 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 77
  177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 177 264
  (Polychromatic418967fa.accept_9_4_6_3_1_179 76 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 177 264 3 25 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 177 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 74 177 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 177 264 (Polychromatic418967fa.accept_7_3_2_5_1_147
  73 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 177 264 3 24 59 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 177 264
  (Polychromatic418967fa.accept_9_8_6_3_1_457 71 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 177 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 70 177 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 177 264 3 23 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 177 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 68
  177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 177 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 67 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 177 264 3 22 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 177 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 65 177 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 177 264 (Polychromatic418967fa.accept_9_1_6_3_1_177
  64 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 177 264 3 21 59 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 177 264
  (Polychromatic418967fa.accept_9_8_6_3_1_457 62 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 177 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 61 177 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 177 264 3 20 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 177 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 59
  177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 177 264
  (Polychromatic418967fa.accept_9_4_6_3_1_179 58 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 177 264 3 19 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 177 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 56 177 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 177 264 (Polychromatic418967fa.accept_9_1_6_3_1_177
  55 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 177 264 3 18 59 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 177 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 53 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 177 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 52 177 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 177 264 3 17 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 177 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 50
  177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 177 264
  (Polychromatic418967fa.accept_9_4_6_3_1_179 49 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 177 264 3 16 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 177 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 47 177 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 177 264 (Polychromatic418967fa.accept_7_4_2_5_1_527
  46 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 177 264 3 15 59 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 177 264
  (Polychromatic418967fa.accept_9_8_6_3_1_457 44 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 177 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 43 177 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 177 264 3 14 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 177 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 41
  177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 177 264
  (Polychromatic418967fa.accept_9_4_6_3_1_179 40 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 177 264 3 13 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 177 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 38 177 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 177 264 (Polychromatic418967fa.accept_9_1_6_3_1_177
  37 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 177 264 3 12 59 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 177 264
  (Polychromatic418967fa.accept_9_8_6_3_1_457 35 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 177 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 34 177 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 177 264 3 11 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 177 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 32
  177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 177 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 31 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 177 264 3 10 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 177 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 29 177 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 177 264 (Polychromatic418967fa.accept_9_1_6_3_1_177
  28 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 177 264 3 9 59 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 177 264
  (Polychromatic418967fa.accept_9_8_6_3_1_457 26 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 177 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 25 177 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 177 264 3 8 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 177 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 23
  177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 177 264
  (Polychromatic418967fa.accept_9_4_6_3_1_179 22 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 177 264 3 7 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 177 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 20 177 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 177 264 (Polychromatic418967fa.accept_9_1_6_3_1_177 19 177 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 177 264 3 6 59 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 177 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 17 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 177 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 16 177 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 177 264 3 5 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 177 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 14
  177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 177 264
  (Polychromatic418967fa.accept_9_4_6_3_1_179 13 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 177 264 3 4 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 177 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 11 177 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 177 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 10 177 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 177 264 3 3 59 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 177 264
  (Polychromatic418967fa.accept_9_8_6_3_1_457 8 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 177 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 7 177 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 177 264 3 2 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 177 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 5 177 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 177 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 4 177 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 177 264 3 1 59 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 177 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 2 177 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 177 264 (Polychromatic418967fa.accept_9_1_6_3_1_177 1 177 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 177
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 89 176 264
  (Eq.refl Bool.true) (allA_succ_of_gcd 88 176 264 88 1 2 3 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 87 176 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 87 176 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 176 264 2 43 88 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 176 264 (accept_3_4 85 176 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 176 264 4 21 44 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 176 264
  (Polychromatic418967fa.accept_7_6_1_5_1_322 83 176 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 176 264 2 41 88 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 176 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 81 176 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 176 264 8 10 22 33 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 176 264 (accept_3_4 79 176 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 176 264 2 39 88 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 77 176 264 11 7 16 24 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 76 176 264 4 19 44 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 176 264
  (Polychromatic418967fa.accept_10_5_6_4_1_64 75 176 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 176 264 2 37 88 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 176 264 (accept_3_4 73 176 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 176 264 8 9 22 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 176 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 71 176 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 176 264 2 35 88 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 176 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 69
  176 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 176 264 4 17 44 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 176 264 (accept_3_4 67
  176 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 176 264 22 3 8 12 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 176 264
  (Polychromatic418967fa.accept_9_2_5_3_1_37 65 176 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 176 264 8 8 22 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 63 176 264 (Polychromatic418967fa.accept_13_11_7_4_1_1561 63 176 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 176 264 2 31 88 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 176 264 (accept_3_4 61 176 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 60 176 264 4 15 44 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 176 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 59 176 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 176 264 2 29 88 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 176 264
  (Polychromatic418967fa.accept_18_3_14_12_1_1141 57 176 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 56 176 264 8 7 22 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 55 176 264 11 5 16 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 54 176 264 2 27 88 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 176 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 53
  176 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 176 264 4 13 44 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 176 264
  (Polychromatic418967fa.accept_9_6_5_3_1_205 51 176 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 176 264 2 25 88 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 176 264 (accept_3_4 49 176 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 176 264 8 6 22 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 176 264 (Polychromatic418967fa.accept_9_2_5_3_1_37 47 176 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 176 264 2 23 88 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 176 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 45
  176 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 176 264 44 1 4 6 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 176 264 (accept_3_4 43
  176 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 176 264 2 21 88 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 176 264
  (Polychromatic418967fa.accept_7_6_1_5_1_322 41 176 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 176 264 8 5 22 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 39 176 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 39 176 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 176 264 2 19 88 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 176 264 (accept_3_4 37 176 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 36 176 264 4 9 44 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 176 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 35 176 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 176 264 2 17 88 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 176 264 11 3 16 24
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 176 264 8 4 22 33
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 176 264
  (accept_3_4 31 176 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 176 264 2 15 88 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 176 264
  (Polychromatic418967fa.accept_9_2_5_3_1_37 29 176 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 176 264 4 7 44 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 176 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 27 176 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 176 264 2 13 88 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 176 264 (accept_3_4 25 176 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 24 176 264 8 3 22 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 176 264 (Polychromatic418967fa.accept_13_10_7_4_1_2262 23 176
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 176 264 22 1 8 12 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 176 264
  (Polychromatic418967fa.accept_15_6_11_9_1_3215 21 176 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 176 264 4 5 44 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 176 264 (accept_3_4 19 176 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18
  176 264 2 9 88 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 176 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 17 176 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 176 264 8 2 22 33 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 176 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 15
  176 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 176 264 2 7 88 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 176 264 (accept_3_4 13
  176 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 176 264 4 3 44 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 11 176 264 11 1 16 24 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 10 176 264 2 5 88 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 176 264
  (Polychromatic418967fa.accept_13_9_7_4_1_953 9 176 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 176 264 8 1 22 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 176 264 (accept_3_4 7 176 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 176
  264 2 3 88 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  176 264 (Polychromatic418967fa.accept_10_5_6_4_1_64 5 176 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 176 264 4 1 44 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 3 176 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 3 176 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 176 264 2 1 88 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 176 264 (accept_3_4 1 176 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 176
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 90 175 264
  (Eq.refl Bool.true) (allA_succ_of_accept 89 175 264 (accept_3_5 89 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 175 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 88 175 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 175 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 87 175 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 175 264 (accept_3_5 86 175 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 175 264 (Polychromatic418967fa.accept_13_7_6_4_1_933
  85 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 175 264
  (Polychromatic418967fa.accept_16_4_15_8_1_2413 84 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 175 264 (accept_3_5 83 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 175 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 82 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 175 264 (Polychromatic418967fa.accept_10_1_5_4_1_276 81 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 175 264 (accept_3_5 80 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 175 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 79 175 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 175 264
  (Polychromatic418967fa.accept_9_6_4_3_1_203 78 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 175 264 (accept_3_5 77 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 175 264 (Polychromatic418967fa.accept_10_6_5_4_1_571 76 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 175 264 (Polychromatic418967fa.accept_13_10_6_4_1_1583 75 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 175 264 (accept_3_5 74 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 175 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 73 175 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 175 264
  (Polychromatic418967fa.accept_13_7_6_4_1_933 72 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 175 264 (accept_3_5 71 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 175 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 70 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 175 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 69 175 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 175 264 (accept_3_5 68 175 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 175 264 (Polychromatic418967fa.accept_13_2_6_4_1_1593 67 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 175 264
  (Polychromatic418967fa.accept_10_6_5_4_1_571 66 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 175 264 (accept_3_5 65 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 175 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 64 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 175 264 (Polychromatic418967fa.accept_13_11_6_4_1_3121 63 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 175 264 (accept_3_5 62 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 175 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 61 175 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 175 264
  (Polychromatic418967fa.accept_9_6_4_3_1_203 60 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 175 264 (accept_3_5 59 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 175 264 (Polychromatic418967fa.accept_14_2_7_12_1_1485 58 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 175 264 (Polychromatic418967fa.accept_13_5_6_4_1_1582 57 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 175 264 (accept_3_5 56 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 175 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 55 175 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 175 264
  (Polychromatic418967fa.accept_13_2_6_4_1_1593 54 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 175 264 (accept_3_5 53 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 175 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 52 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 175 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 51 175 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 175 264 (accept_3_5 50 175 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 175 264 (Polychromatic418967fa.accept_10_9_5_4_1_966 49 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 175 264
  (Polychromatic418967fa.accept_13_9_6_4_1_2243 48 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 175 264 (accept_3_5 47 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 175 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 46 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 175 264 (Polychromatic418967fa.accept_20_5_15_4_1_7635 45 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 175 264 (accept_3_5 44 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 175 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 43 175 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 175 264
  (Polychromatic418967fa.accept_9_6_4_3_1_203 42 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 175 264 (accept_3_5 41 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 175 264 (Polychromatic418967fa.accept_19_2_4_17_1_12087 40 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 175 264 (Polychromatic418967fa.accept_10_9_5_4_1_966 39 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 175 264 (accept_3_5 38 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 175 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 37 175 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 175 264
  (Polychromatic418967fa.accept_10_6_5_4_1_571 36 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 175 264 (accept_3_5 35 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 175 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 34 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 175 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 33 175 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 175 264 (accept_3_5 32 175 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 175 264 (Polychromatic418967fa.accept_10_1_5_4_1_276 31 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 175 264
  (Polychromatic418967fa.accept_14_2_7_12_1_1485 30 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 175 264 (accept_3_5 29 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 175 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 28 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 175 264 (Polychromatic418967fa.accept_15_12_10_9_1_798 27 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 175 264 (accept_3_5 26 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 175 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 25 175 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 175 264
  (Polychromatic418967fa.accept_9_6_4_3_1_203 24 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 175 264 (accept_3_5 23 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 175 264 (Polychromatic418967fa.accept_13_9_6_4_1_2243 22 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 175 264 (Polychromatic418967fa.accept_10_1_5_4_1_276 21 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 175 264 (accept_3_5 20 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 175 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 19 175 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 175 264
  (Polychromatic418967fa.accept_13_5_6_4_1_1582 18 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 175 264 (accept_3_5 17 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 175 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 16 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 175 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 15 175 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 175 264 (accept_3_5 14 175 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 175 264 (Polychromatic418967fa.accept_17_13_5_9_1_1762 13 175 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 175 264
  (Polychromatic418967fa.accept_15_12_10_9_1_798 12 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 175 264 (accept_3_5 11 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 175 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 10 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 175 264 (Polychromatic418967fa.accept_10_9_5_4_1_966 9 175 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 175 264 (accept_3_5 8 175 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 175 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 7 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 175 264
  (Polychromatic418967fa.accept_9_6_4_3_1_203 6 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 175 264 (accept_3_5 5 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  175 264 (Polychromatic418967fa.accept_15_4_10_9_1_4298 4 175 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 175 264 (Polychromatic418967fa.accept_15_3_10_9_1_769 3 175 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 175 264 (accept_3_5 2 175 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 175 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 1 175 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 175
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 91 174 264
  (Eq.refl Bool.true) (allA_succ_of_gcd 90 174 264 6 15 29 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 174 264 (Polychromatic418967fa.accept_20_9_14_4_1_4540 89 174
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 174 264 2 44 87 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 174 264 3 29 58 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 174 264 2 43 87
  132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 174 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 85 174 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 174 264 6 14 29 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 174 264 (Polychromatic418967fa.accept_14_13_6_12_1_3126 83 174 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 174 264 2 41 87 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 174 264 3 27 58 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 174 264 2 40 87 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 174 264
  (Polychromatic418967fa.accept_13_1_5_4_1_463 79 174 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 174 264 6 13 29 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 174 264 (Polychromatic418967fa.accept_13_12_5_4_1_3133 77 174 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 174 264 2 38 87 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 174 264 3 25 58 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 174 264 2 37 87 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 174 264
  (Polychromatic418967fa.accept_19_16_3_17_1_6575 73 174 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 72 174 264 6 12 29 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 71 174 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 71 174 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 174 264 2 35 87 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 174 264 3 23 58 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 174 264 2 34 87 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 174 264
  (Polychromatic418967fa.accept_7_4_6_5_1_141 67 174 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 174 264 6 11 29 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 174 264 (Polychromatic418967fa.accept_17_14_4_9_1_2792 65 174 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 174 264 2 32 87 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 174 264 3 21 58 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 174 264 2 31 87 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 174 264
  (Polychromatic418967fa.accept_13_9_5_4_1_1591 61 174 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 174 264 6 10 29 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 174 264 (Polychromatic418967fa.accept_19_2_3_17_1_5146 59 174 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 174 264 2 29 87 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 174 264 3 19 58 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 174 264 2 28 87 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 174 264
  (Polychromatic418967fa.accept_14_13_6_12_1_3126 55 174 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 54 174 264 6 9 29 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 53 174 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 53 174 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 174 264 2 26 87 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 174 264 3 17 58 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 174 264 2 25 87 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 174 264
  (Polychromatic418967fa.accept_13_10_5_4_1_3107 49 174 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 174 264 6 8 29 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 174 264 (Polychromatic418967fa.accept_17_13_4_9_1_6390 47 174 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 174 264 2 23 87 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 174 264 3 15 58 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 174 264 2 22 87 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 174 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 43 174 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 174 264 6 7 29 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 174 264 (Polychromatic418967fa.accept_13_2_5_4_1_3926 41 174 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 174 264 2 20 87 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 174 264 3 13 58 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 174 264 2 19 87 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 174 264
  (Polychromatic418967fa.accept_21_16_6_12_1_2706 37 174 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 36 174 264 6 6 29 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 35 174 264 (Polychromatic418967fa.accept_13_9_5_4_1_1591 35 174 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 174 264 2 17 87 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 174 264 3 11 58 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 174 264 2 16 87 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 174 264
  (Polychromatic418967fa.accept_17_14_4_9_1_2792 31 174 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 174 264 6 5 29 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 174 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 29 174 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 174 264 2 14 87 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 174 264 3 9 58 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 174 264 2 13 87 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 174 264
  (Polychromatic418967fa.accept_7_4_6_5_1_141 25 174 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 174 264 6 4 29 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 174 264 (Polychromatic418967fa.accept_13_10_5_4_1_3107 23 174 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 174 264 2 11 87 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 174 264 3 7 58 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 174 264 2 10 87 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 174 264
  (Polychromatic418967fa.accept_13_6_5_4_1_3924 19 174 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 174 264 6 3 29 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 174 264 (Polychromatic418967fa.accept_21_17_6_12_1_10174 17 174 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 174 264 2 8 87 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 174 264 3 5 58 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 174 264 2 7 87 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 174 264
  (Polychromatic418967fa.accept_14_13_6_12_1_3126 13 174 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 174 264 6 2 29 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 174 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 11 174 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 174 264 2 5 87 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 174 264 3 3 58 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 174 264 2 4 87 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 174 264
  (Polychromatic418967fa.accept_21_7_6_12_1_10316 7 174 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 174 264 6 1 29 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 174 264 (Polychromatic418967fa.accept_19_5_3_17_1_6557 5 174 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 174 264 2 2 87 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 174 264 3 1 58 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 174 264 2 1 87 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 174 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 1
  174 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 174
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 92 173 264
  (Eq.refl Bool.true) (allA_succ_of_accept 91 173 264 (accept_3_4 91 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 90 173 264 (Polychromatic418967fa.accept_19_14_2_17_1_678 90 173 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 173 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 89 173 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 173 264 (accept_3_4 88 173 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 173 264 (Polychromatic418967fa.accept_9_6_2_3_1_771
  87 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 173 264
  (Polychromatic418967fa.accept_9_5_2_3_1_194 86 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 173 264 (accept_3_4 85 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 173 264 (Polychromatic418967fa.accept_16_4_13_8_1_3424 84 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 173 264 (Polychromatic418967fa.accept_16_3_13_8_1_1594 83 173 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 173 264 (accept_3_4 82 173 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 173 264 (Polychromatic418967fa.accept_18_9_11_12_1_5727 81 173
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 173 264
  (Polychromatic418967fa.accept_9_8_2_3_1_447 80 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 173 264 (accept_3_4 79 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 173 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 78 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 173 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 77 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 173 264 (accept_3_4 76 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 173 264 (Polychromatic418967fa.accept_16_11_13_8_1_1578 75 173 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 173 264
  (Polychromatic418967fa.accept_15_14_8_9_1_1452 74 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 173 264 (accept_3_4 73 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 173 264 (Polychromatic418967fa.accept_19_15_2_17_1_5163 72 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 173 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 71 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 173 264 (accept_3_4 70 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 173 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 69 173 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 173 264
  (Polychromatic418967fa.accept_9_5_2_3_1_194 68 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 173 264 (accept_3_4 67 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 173 264 (Polychromatic418967fa.accept_14_10_5_12_1_3995 66 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 173 264 (Polychromatic418967fa.accept_23_19_12_11_1_9742 65 173 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 173 264 (accept_3_4 64 173 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 173 264 (Polychromatic418967fa.accept_14_7_5_12_1_1439 63 173
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 173 264
  (Polychromatic418967fa.accept_9_8_2_3_1_447 62 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 173 264 (accept_3_4 61 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 173 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 60 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 173 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 59 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 173 264 (accept_3_4 58 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 173 264 (Polychromatic418967fa.accept_10_7_3_4_1_978 57 173 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 173 264
  (Polychromatic418967fa.accept_21_14_5_12_1_10220 56 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 173 264 (accept_3_4 55 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 173 264 (Polychromatic418967fa.accept_19_16_2_17_1_8049 54 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 173 264 (Polychromatic418967fa.accept_9_8_2_3_1_447
  53 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 173 264 (accept_3_4 52
  173 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 173 264
  (Polychromatic418967fa.accept_9_6_2_3_1_771 51 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 173 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 50 173 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 173 264 (accept_3_4 49 173 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 173 264 (Polychromatic418967fa.accept_15_3_8_9_1_795 48 173 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 173 264
  (Polychromatic418967fa.accept_10_7_3_4_1_978 47 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 173 264 (accept_3_4 46 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 173 264 (Polychromatic418967fa.accept_14_3_5_12_1_4000 45 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 173 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 44 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 173 264 (accept_3_4 43 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 173 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 42 173 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 173 264
  (Polychromatic418967fa.accept_9_5_2_3_1_194 41 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 173 264 (accept_3_4 40 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 173 264 (Polychromatic418967fa.accept_10_9_3_4_1_985 39 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 173 264 (Polychromatic418967fa.accept_14_10_5_12_1_3995 38 173 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 173 264 (accept_3_4 37 173 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 173 264 (Polychromatic418967fa.accept_16_4_13_8_1_3424 36 173
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 173 264
  (Polychromatic418967fa.accept_9_8_2_3_1_447 35 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 173 264 (accept_3_4 34 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 173 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 33 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 173 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 32 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 173 264 (accept_3_4 31 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 173 264 (Polychromatic418967fa.accept_21_9_5_12_1_10145 30 173 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 173 264
  (Polychromatic418967fa.accept_10_9_3_4_1_985 29 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 173 264 (accept_3_4 28 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 173 264 (Polychromatic418967fa.accept_10_7_3_4_1_978 27 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 173 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 26 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 173 264 (accept_3_4 25 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 173 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 24 173 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 173 264
  (Polychromatic418967fa.accept_9_5_2_3_1_194 23 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 173 264 (accept_3_4 22 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 173 264 (Polychromatic418967fa.accept_14_7_5_12_1_1439 21 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 173 264 (Polychromatic418967fa.accept_16_4_13_8_1_3424 20 173 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 173 264 (accept_3_4 19 173 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 173 264 (Polychromatic418967fa.accept_15_3_8_9_1_795 18 173
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 173 264
  (Polychromatic418967fa.accept_9_8_2_3_1_447 17 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 173 264 (accept_3_4 16 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 173 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 173 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 14 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 173 264 (accept_3_4 13 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 173 264 (Polychromatic418967fa.accept_16_12_13_8_1_2409 12 173 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 173 264
  (Polychromatic418967fa.accept_16_11_13_8_1_1578 11 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 173 264 (accept_3_4 10 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 173 264 (Polychromatic418967fa.accept_10_9_3_4_1_985 9 173 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 173 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 8 173 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 173 264 (accept_3_4 7 173 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 173 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 6
  173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 173 264
  (Polychromatic418967fa.accept_9_5_2_3_1_194 5 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 173 264 (accept_3_4 4 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  173 264 (Polychromatic418967fa.accept_14_3_5_12_1_4000 3 173 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 173 264 (Polychromatic418967fa.accept_15_2_8_9_1_4294 2 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 173 264 (accept_3_4 1 173 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 173
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 93 172 264
  (Eq.refl Bool.true) (allA_succ_of_gcd 92 172 264 4 23 43 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 172 264 (Polychromatic418967fa.accept_15_1_7_9_1_20 91 172 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 172 264 2 45 86 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 172 264 (accept_3_5 89
  172 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 172 264 4 22 43 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 172 264
  (Polychromatic418967fa.accept_9_6_1_3_1_191 87 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 172 264 2 43 86 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 172 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 85 172 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 172 264 4 21 43 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 172 264 (accept_3_5 83 172 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 172 264 2 41 86 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 172 264 (Polychromatic418967fa.accept_16_1_12_8_1_2405
  81 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 172 264 4 20 43 66
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 172 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 79 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 172 264 2 39 86 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 172 264 (accept_3_5 77 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 172 264 4 19 43 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 172 264 (Polychromatic418967fa.accept_16_11_12_8_1_1592 75 172 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 172 264 2 37 86 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 172 264
  (Polychromatic418967fa.accept_15_13_7_9_1_3210 73 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 172 264 4 18 43 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 172 264 (accept_3_5 71 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 172 264 2 35 86 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 172 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 69 172 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 172 264 4 17 43 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 172 264
  (Polychromatic418967fa.accept_9_4_1_3_1_190 67 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 172 264 2 33 86 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 172 264 (accept_3_5 65 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 172 264 4 16 43 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 172 264 (Polychromatic418967fa.accept_16_15_12_8_1_4585 63 172 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 172 264 2 31 86 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 172 264
  (Polychromatic418967fa.accept_9_7_1_3_1_443 61 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 172 264 4 15 43 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 172 264 (accept_3_5 59 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 172 264 2 29 86 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 172 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 57 172 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 172 264 4 14 43 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 172 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 55 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 172 264 2 27 86 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 172 264 (accept_3_5 53 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 172 264 4 13 43 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 172 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 51 172 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 172 264 2 25 86 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 172 264
  (Polychromatic418967fa.accept_9_4_1_3_1_190 49 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 172 264 4 12 43 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 172 264 (accept_3_5 47 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 172 264 2 23 86 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 172 264 (Polychromatic418967fa.accept_16_13_12_8_1_2451 45 172 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 172 264 4 11 43 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 172 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 43 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 172 264 2 21 86 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 172 264 (accept_3_5 41 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 172 264 4 10 43 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 172 264 (Polychromatic418967fa.accept_16_7_12_8_1_2450 39 172 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 172 264 2 19 86 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 172 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 37 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 172 264 4 9 43 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 172 264 (accept_3_5 35 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34
  172 264 2 17 86 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 33 172 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 33 172 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 172 264 4 8 43 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 172 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 31
  172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 172 264 2 15 86 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 172 264 (accept_3_5 29
  172 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 172 264 4 7 43 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 172 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 27 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 172 264 2 13 86 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 172 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 25 172 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 172 264 4 6 43 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 172 264 (accept_3_5 23 172 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 172 264 2 11 86 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 172 264 (Polychromatic418967fa.accept_16_5_12_8_1_2521
  21 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 172 264 4 5 43 66
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 172 264
  (Polychromatic418967fa.accept_16_3_12_8_1_808 19 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 172 264 2 9 86 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 172 264 (accept_3_5 17 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 172 264 4 4 43 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 15 172 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 15 172 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 172 264 2 7 86 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 172 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 13
  172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 172 264 4 3 43 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 172 264 (accept_3_5 11
  172 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 172 264 2 5 86 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 172 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 9 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 172 264 4 2 43 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 172 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 7 172 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 172 264 2 3 86 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 172 264 (accept_3_5 5 172 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 4 172 264 4 1 43 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 172 264 (Polychromatic418967fa.accept_16_3_12_8_1_808 3 172 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 172 264 2 1 86 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 172 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 1 172 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 172 264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 94 171 264 (Eq.refl Bool.true) (allA_succ_of_gcd 93 171 264 3 31 57 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 171 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 92 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 171 264 (Polychromatic418967fa.accept_15_1_6_9_1_254 91 171 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 171 264 3 30 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 171 264 (Polychromatic418967fa.accept_13_11_2_4_1_1590
  89 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 171 264
  (Polychromatic418967fa.accept_17_3_1_9_1_9012 88 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 171 264 3 29 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 171 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 86 171 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 171 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 85
  171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 171 264 3 28 57 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 171 264
  (Polychromatic418967fa.accept_13_5_2_4_1_3955 83 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 171 264 (Polychromatic418967fa.accept_18_10_9_12_1_3259 82 171 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 171 264 3 27 57 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 171 264
  (Polychromatic418967fa.accept_21_17_3_12_1_3986 80 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 171 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 79 171 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 171 264 3 26 57 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 171 264
  (Polychromatic418967fa.accept_10_7_1_4_1_1447 77 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 171 264 (Polychromatic418967fa.accept_13_11_2_4_1_1590 76 171 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 171 264 3 25 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 171 264 (Polychromatic418967fa.accept_15_14_6_9_1_2274
  74 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 171 264
  (Polychromatic418967fa.accept_20_13_11_4_1_2042 73 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 72 171 264 3 24 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 71 171 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 71 171 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 171 264
  (Polychromatic418967fa.accept_13_5_2_4_1_3955 70 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 171 264 3 23 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 171 264 (Polychromatic418967fa.accept_16_4_11_8_1_1574 68 171 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 171 264
  (Polychromatic418967fa.accept_10_7_1_4_1_1447 67 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 171 264 3 22 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 171 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 65 171 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 171 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 64
  171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 171 264 3 21 57 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 171 264
  (Polychromatic418967fa.accept_21_20_3_12_1_5493 62 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 171 264 (Polychromatic418967fa.accept_14_5_3_12_1_324 61 171 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 171 264 3 20 57 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 171 264
  (Polychromatic418967fa.accept_15_14_6_9_1_2274 59 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 171 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 58 171 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 171 264 3 19 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 171 264 (Polychromatic418967fa.accept_15_11_6_9_1_3236
  56 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 171 264
  (Polychromatic418967fa.accept_10_5_1_4_1_1444 55 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 171 264 3 18 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 171 264 (Polychromatic418967fa.accept_16_5_11_8_1_3431 53 171 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 171 264
  (Polychromatic418967fa.accept_16_4_11_8_1_1574 52 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 171 264 3 17 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 171 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 50 171 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 171 264 (Polychromatic418967fa.accept_15_4_6_9_1_2269
  49 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 171 264 3 16 57 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 171 264
  (Polychromatic418967fa.accept_10_7_1_4_1_1447 47 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 171 264 (Polychromatic418967fa.accept_15_1_6_9_1_254 46 171 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 171 264 3 15 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 171 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 44
  171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 171 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 43 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 171 264 3 14 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 171 264 (Polychromatic418967fa.accept_15_11_6_9_1_3236 41 171 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 171 264
  (Polychromatic418967fa.accept_18_4_9_12_1_1175 40 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 171 264 3 13 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 171 264 (Polychromatic418967fa.accept_13_12_2_4_1_3131 38 171 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 171 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 37 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 171 264 3 12 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 171 264 (Polychromatic418967fa.accept_10_5_1_4_1_1444 35 171 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 171 264
  (Polychromatic418967fa.accept_15_4_6_9_1_2269 34 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 171 264 3 11 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 171 264 (Polychromatic418967fa.accept_13_6_2_4_1_923 32 171 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 171 264 (Polychromatic418967fa.accept_13_5_2_4_1_3955
  31 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 171 264 3 10 57 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 171 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 29 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 171 264 (Polychromatic418967fa.accept_16_12_11_8_1_832 28 171 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 171 264 3 9 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 171 264 (Polychromatic418967fa.accept_15_11_6_9_1_3236
  26 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 171 264
  (Polychromatic418967fa.accept_10_5_1_4_1_1444 25 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 171 264 3 8 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 171 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 23 171 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 171 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 22 171 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 171 264 3 7 57 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 171 264
  (Polychromatic418967fa.accept_16_4_11_8_1_1574 20 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 171 264 (Polychromatic418967fa.accept_13_6_2_4_1_923 19 171 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 171 264 3 6 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 171 264 (Polychromatic418967fa.accept_10_7_1_4_1_1447
  17 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 171 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 16 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 171 264 3 5 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 171 264 (Polychromatic418967fa.accept_15_14_6_9_1_2274 14 171 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 171 264 (Polychromatic418967fa.accept_16_13_11_8_1_2449 13 171
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 171 264 3 4 57 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 171 264
  (Polychromatic418967fa.accept_13_11_2_4_1_1590 11 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 171 264 (Polychromatic418967fa.accept_17_10_1_9_1_11372 10 171 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 171 264 3 3 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 171 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 8
  171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 171 264
  (Polychromatic418967fa.accept_10_7_1_4_1_1447 7 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 171 264 3 2 57 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 171 264 (Polychromatic418967fa.accept_10_5_1_4_1_1444 5 171 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 171 264 (Polychromatic418967fa.accept_15_4_6_9_1_2269 4 171 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 171 264 3 1 57 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 171 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 2 171 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 171 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 1 171 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 171
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 95 170
  264 (Eq.refl Bool.true) (allA_succ_of_gcd 94 170 264 2 47 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 170 264 (Polychromatic418967fa.accept_15_3_5_9_1_764 93 170 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 170 264 2 46 85 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 170 264 (accept_3_4 91
  170 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 170 264 2 45 85 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 170 264
  (Polychromatic418967fa.accept_15_14_5_9_1_2284 89 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 170 264 2 44 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 170 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 87 170 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 170 264 2 43 85 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 170 264 (accept_3_4 85 170 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 170 264 2 42 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 170 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 83
  170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 170 264 2 41 85 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 170 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 81 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 170 264 2 40 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 170 264 (accept_3_4 79 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 170 264 2 39 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 170 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 77 170 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 170 264 2 38 85 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 170 264
  (Polychromatic418967fa.accept_13_10_1_4_1_3103 75 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 170 264 2 37 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 170 264 (accept_3_4 73 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 170 264 2 36 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 170 264 (Polychromatic418967fa.accept_15_11_5_9_1_3205 71 170 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 170 264 2 35 85 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 170 264
  (Polychromatic418967fa.accept_9_6_8_3_1_183 69 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 170 264 2 34 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 170 264 (accept_3_4 67 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 170 264 2 33 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 170 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 65 170 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 170 264 2 32 85 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 170 264
  (Polychromatic418967fa.accept_14_7_2_12_1_1430 63 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 170 264 2 31 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 170 264 (accept_3_4 61 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 170 264 2 30 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 170 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 59 170 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 170 264 2 29 85 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 170 264
  (Polychromatic418967fa.accept_13_5_1_4_1_3966 57 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 170 264 2 28 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 170 264 (accept_3_4 55 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 170 264 2 27 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 170 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 53 170 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 170 264 2 26 85 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 170 264
  (Polychromatic418967fa.accept_9_6_8_3_1_183 51 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 170 264 2 25 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 170 264 (accept_3_4 49 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 170 264 2 24 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 170 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 47 170 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 170 264 2 23 85 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 170 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 45 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 170 264 2 22 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 170 264 (accept_3_4 43 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 170 264 2 21 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 170 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 41 170 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 170 264 2 20 85 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 170 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 39 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 170 264 2 19 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 170 264 (accept_3_4 37 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 170 264 2 18 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 170 264 (Polychromatic418967fa.accept_14_7_2_12_1_1430 35 170 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 170 264 2 17 85 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 170 264
  (Polychromatic418967fa.accept_9_6_8_3_1_183 33 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 170 264 2 16 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 170 264 (accept_3_4 31 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 170 264 2 15 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 170 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 29 170 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 170 264 2 14 85 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 170 264
  (Polychromatic418967fa.accept_15_12_5_9_1_3234 27 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 170 264 2 13 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 170 264 (accept_3_4 25 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 170 264 2 12 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 170 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 23 170 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 170 264 2 11 85 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 170 264
  (Polychromatic418967fa.accept_14_7_2_12_1_1430 21 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 170 264 2 10 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 170 264 (accept_3_4 19 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 170 264 2 9 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 170 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 17 170 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 170 264 2 8 85 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 170 264
  (Polychromatic418967fa.accept_9_6_8_3_1_183 15 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 170 264 2 7 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 170 264 (accept_3_4 13 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 170 264 2 6 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 170 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 11 170 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 170 264 2 5 85 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 170 264
  (Polychromatic418967fa.accept_21_9_2_12_1_10144 9 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 170 264 2 4 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 170 264 (accept_3_4 7 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 170
  264 2 3 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  170 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 5 170 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 170 264 2 2 85 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 170 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 3 170 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 170 264 2 1 85 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 170 264 (accept_3_4 1 170 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 170
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 96 169
  264 (Eq.refl Bool.true) (allA_succ_of_accept 95 169 264 (accept_3_5 95 169 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 94 169 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 94 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 169 264 (Polychromatic418967fa.accept_10_3_9_4_1_960
  93 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 169 264 (accept_3_5 92
  169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 169 264
  (Polychromatic418967fa.accept_9_1_7_3_1_41 91 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 90 169 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 90 169 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 169 264 (accept_3_5 89 169 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 169 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 88 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 169 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 87
  169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 169 264 (accept_3_5 86
  169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 169 264
  (Polychromatic418967fa.accept_9_4_7_3_1_43 85 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 169 264 (Polychromatic418967fa.accept_16_4_9_8_1_2509 84 169 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 169 264 (accept_3_5 83 169 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 169 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 82 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 169 264 (Polychromatic418967fa.accept_7_4_1_5_1_540
  81 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 169 264 (accept_3_5 80
  169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 169 264
  (Polychromatic418967fa.accept_16_15_9_8_1_2440 79 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 169 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 78 169 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 169 264 (accept_3_5 77 169 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 169 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 76 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 169 264 (Polychromatic418967fa.accept_10_5_9_4_1_1420
  75 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 169 264 (accept_3_5 74
  169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 169 264
  (Polychromatic418967fa.accept_7_3_1_5_1_44 73 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 169 264 (Polychromatic418967fa.accept_15_12_4_9_1_3204 72 169 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 169 264 (accept_3_5 71 169 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 169 264 (Polychromatic418967fa.accept_15_10_4_9_1_3203 70 169 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 169 264
  (Polychromatic418967fa.accept_7_6_1_5_1_322 69 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 169 264 (accept_3_5 68 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 169 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 67 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 169 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 66 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 169 264 (accept_3_5 65 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 169 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 64 169 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 169 264
  (Polychromatic418967fa.accept_10_3_9_4_1_960 63 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 169 264 (accept_3_5 62 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 169 264 (Polychromatic418967fa.accept_17_10_16_9_1_5127 61 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 169 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 60 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 169 264 (accept_3_5 59 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 169 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 58 169 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 169 264
  (Polychromatic418967fa.accept_15_12_4_9_1_3204 57 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 169 264 (accept_3_5 56 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 169 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 55 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 169 264 (Polychromatic418967fa.accept_20_14_9_4_1_7517 54 169 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 169 264 (accept_3_5 53 169 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 169 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 52 169 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 169 264
  (Polychromatic418967fa.accept_9_6_7_3_1_436 51 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 169 264 (accept_3_5 50 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 169 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 49 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 169 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 48 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 169 264 (accept_3_5 47 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 169 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 46 169 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 169 264
  (Polychromatic418967fa.accept_7_3_1_5_1_44 45 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 169 264 (accept_3_5 44 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 169 264 (Polychromatic418967fa.accept_10_3_9_4_1_960 43 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 169 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 42 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 169 264 (accept_3_5 41 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 169 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 40 169 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 169 264
  (Polychromatic418967fa.accept_7_4_1_5_1_540 39 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 169 264 (accept_3_5 38 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 169 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 37 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 169 264 (Polychromatic418967fa.accept_15_6_4_9_1_1438 36 169 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 169 264 (accept_3_5 35 169 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 169 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 34 169 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 169 264
  (Polychromatic418967fa.accept_9_6_7_3_1_436 33 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 169 264 (accept_3_5 32 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 169 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 31 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 169 264 (Polychromatic418967fa.accept_17_13_16_9_1_5128 30 169 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 169 264 (accept_3_5 29 169 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 169 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 28 169 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 169 264
  (Polychromatic418967fa.accept_7_6_1_5_1_322 27 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 169 264 (accept_3_5 26 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 169 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 25 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 169 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 24 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 169 264 (accept_3_5 23 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 169 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 22 169 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 169 264
  (Polychromatic418967fa.accept_15_6_4_9_1_1438 21 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 169 264 (accept_3_5 20 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 169 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 19 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 169 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 18 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 169 264 (accept_3_5 17 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 169 264 (Polychromatic418967fa.accept_26_16_13_4_1_8818 16 169 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 169 264
  (Polychromatic418967fa.accept_9_6_7_3_1_436 15 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 169 264 (accept_3_5 14 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 169 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 13 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 169 264 (Polychromatic418967fa.accept_15_12_4_9_1_3204 12 169 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 169 264 (accept_3_5 11 169 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 169 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 10 169 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 169 264
  (Polychromatic418967fa.accept_21_9_1_12_1_3984 9 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 169 264 (accept_3_5 8 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  169 264 (Polychromatic418967fa.accept_16_7_9_8_1_829 7 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 169 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 6 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 169 264 (accept_3_5 5 169 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 169 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 4 169 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 169 264
  (Polychromatic418967fa.accept_7_3_1_5_1_44 3 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 169 264 (accept_3_5 2 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  169 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 1 169 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 169
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 97 168
  264 (Eq.refl Bool.true) (allA_succ_of_gcd 96 168 264 24 4 7 11 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 168 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 95 168 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 168 264 2 47 84 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 93 168 264 3 31 56 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 92 168 264 4 23 42
  66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 168 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 91 168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 168 264 6 15 28 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 168 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 89 168 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 168 264 8 11 21 33 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 168 264 3 29 56 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 168 264 2 43 84 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 168 264
  (Polychromatic418967fa.accept_9_4_6_3_1_179 85 168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 168 264 12 7 14 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 168 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 83 168 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 168 264 2 41 84 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 168 264 3 27 56 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 168 264 8 10 21 33 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 168 264
  (Polychromatic418967fa.accept_9_7_6_3_1_456 79 168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 168 264 6 13 28 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 168 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 77 168 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 168 264 4 19 42 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 168 264 3 25 56 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 168 264 2 37 84 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 168 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 73 168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 168 264 24 3 7 11 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 168 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 71 168 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 168 264 2 35 84 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 168 264 3 23 56 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 168 264 4 17 42 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 168 264
  (Polychromatic418967fa.accept_9_4_6_3_1_179 67 168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 168 264 6 11 28 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 168 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 65 168 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 168 264 8 8 21 33 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 168 264 3 21 56 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 168 264 2 31 84 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 168 264
  (Polychromatic418967fa.accept_9_7_6_3_1_456 61 168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 168 264 12 5 14 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 168 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 59 168 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 168 264 2 29 84 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 168 264 3 19 56 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 168 264 8 7 21 33 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 168 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 55 168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 168 264 6 9 28 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 168 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 53 168 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 168 264 4 13 42 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 168 264 3 17 56 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 168 264 2 25 84 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 168 264
  (Polychromatic418967fa.accept_9_4_6_3_1_179 49 168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 168 264 24 2 7 11 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 168 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 47 168 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 168 264 2 23 84 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 168 264 3 15 56 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 168 264 4 11 42 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 168 264
  (Polychromatic418967fa.accept_9_7_6_3_1_456 43 168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 168 264 6 7 28 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 168 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 41 168 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 168 264 8 5 21 33 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 168 264 3 13 56 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 168 264 2 19 84 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 168 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 37 168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 168 264 12 3 14 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 168 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 35 168 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 168 264 2 17 84 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 168 264 3 11 56 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 168 264 8 4 21 33 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 168 264
  (Polychromatic418967fa.accept_9_4_6_3_1_179 31 168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 168 264 6 5 28 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 168 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 29 168 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 168 264 4 7 42 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 168 264 3 9 56 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 168 264 2 13 84 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 168 264
  (Polychromatic418967fa.accept_9_7_6_3_1_456 25 168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 168 264 24 1 7 11 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 168 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 23 168 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 168 264 2 11 84 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 168 264 3 7 56 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 168 264 4 5 42 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 168 264 (Polychromatic418967fa.accept_9_1_6_3_1_177 19
  168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 168 264 6 3 28 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 168 264
  (Polychromatic418967fa.accept_9_8_6_3_1_457 17 168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 168 264 8 2 21 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 15 168 264 3 5 56 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 14 168 264 2 7 84 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 168 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 13 168 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 168 264 12 1 14 22 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 168 264
  (Polychromatic418967fa.accept_9_2_6_3_1_178 11 168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 168 264 2 5 84 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 9 168 264 3 3 56 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 8 168 264 8 1 21 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 7 168 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 7 168 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 168 264 6 1 28 44 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 168 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 5
  168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 168 264 4 1 42 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 168 264 3 1 56 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 168 264 2 1 84 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 168 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 1 168 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 168 264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 98 167 264 (Eq.refl Bool.true) (allA_succ_of_accept 97 167 264 (accept_3_4 97 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 167 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 96 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 167 264
  (Polychromatic418967fa.accept_7_4_6_5_1_141 95 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 167 264 (accept_3_4 94 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 167 264 (Polychromatic418967fa.accept_10_3_7_4_1_584 93 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 167 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 92 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 167 264 (accept_3_4 91 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 167 264 (Polychromatic418967fa.accept_13_12_11_4_1_3111 90 167 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 167 264
  (Polychromatic418967fa.accept_9_8_5_3_1_777 89 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 167 264 (accept_3_4 88 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 167 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 87 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 167 264 (Polychromatic418967fa.accept_13_8_11_4_1_1553 86 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 167 264 (accept_3_4 85 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 167 264 (Polychromatic418967fa.accept_13_6_11_4_1_938 84 167
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 167 264
  (Polychromatic418967fa.accept_9_2_5_3_1_37 83 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 167 264 (accept_3_4 82 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 167 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 81 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 167 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 80 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 167 264 (accept_3_4 79 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 167 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 78 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 167 264
  (Polychromatic418967fa.accept_13_12_11_4_1_3111 77 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 167 264 (accept_3_4 76 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 167 264 (Polychromatic418967fa.accept_13_10_11_4_1_2248 75 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 167 264 (Polychromatic418967fa.accept_7_4_6_5_1_141
  74 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 167 264 (accept_3_4 73
  167 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 167 264
  (Polychromatic418967fa.accept_10_2_7_4_1_967 72 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 167 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 71 167 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 167 264 (accept_3_4 70 167 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 167 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 69 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 167 264 (Polychromatic418967fa.accept_15_8_2_9_1_3200
  68 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 167 264 (accept_3_4 67
  167 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 167 264
  (Polychromatic418967fa.accept_21_3_20_12_1_10252 66 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 167 264 (Polychromatic418967fa.accept_9_2_5_3_1_37 65 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 167 264 (accept_3_4 64 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 167 264 (Polychromatic418967fa.accept_10_3_7_4_1_584 63 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 167 264
  (Polychromatic418967fa.accept_9_8_5_3_1_777 62 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 167 264 (accept_3_4 61 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 167 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 60 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 167 264 (Polychromatic418967fa.accept_13_7_11_4_1_2247 59 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 167 264 (accept_3_4 58 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 167 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 57 167 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 167 264
  (Polychromatic418967fa.accept_9_2_5_3_1_37 56 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 167 264 (accept_3_4 55 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 167 264 (Polychromatic418967fa.accept_13_2_11_4_1_445 54 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 167 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 53 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 167 264 (accept_3_4 52 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 167 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 51 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 167 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 50 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 167 264 (accept_3_4 49 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 167 264 (Polychromatic418967fa.accept_14_6_13_12_1_810 48 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 167 264 (Polychromatic418967fa.accept_9_2_5_3_1_37 47 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 167 264 (accept_3_4 46 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 167 264 (Polychromatic418967fa.accept_13_6_11_4_1_938 45 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 167 264
  (Polychromatic418967fa.accept_9_8_5_3_1_777 44 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 167 264 (accept_3_4 43 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 167 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 42 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 167 264 (Polychromatic418967fa.accept_10_1_7_4_1_968 41 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 167 264 (accept_3_4 40 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 167 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 39 167 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 167 264
  (Polychromatic418967fa.accept_9_2_5_3_1_37 38 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 167 264 (accept_3_4 37 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 167 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 36 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 167 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 35 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 167 264 (accept_3_4 34 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 167 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 33 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 167 264
  (Polychromatic418967fa.accept_7_4_6_5_1_141 32 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 167 264 (accept_3_4 31 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 167 264 (Polychromatic418967fa.accept_21_9_20_12_1_5564 30 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 167 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 29 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 167 264 (accept_3_4 28 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 167 264 (Polychromatic418967fa.accept_18_9_5_12_1_9813 27 167 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 167 264
  (Polychromatic418967fa.accept_9_8_5_3_1_777 26 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 167 264 (accept_3_4 25 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 167 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 24 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 167 264 (Polychromatic418967fa.accept_10_3_7_4_1_584 23 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 167 264 (accept_3_4 22 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 167 264 (Polychromatic418967fa.accept_10_1_7_4_1_968 21 167
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 167 264
  (Polychromatic418967fa.accept_9_2_5_3_1_37 20 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 167 264 (accept_3_4 19 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 167 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 18 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 167 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 17 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 167 264 (accept_3_4 16 167 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 167 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 15 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 167 264
  (Polychromatic418967fa.accept_19_14_15_17_1_3877 14 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 167 264 (accept_3_4 13 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 167 264 (Polychromatic418967fa.accept_10_2_7_4_1_967 12 167 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 167 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 11 167 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 167 264 (accept_3_4 10 167 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 167 264 (Polychromatic418967fa.accept_16_9_7_8_1_1588
  9 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 167 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 8 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 167 264 (accept_3_4 7 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  167 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 6 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 167 264 (Polychromatic418967fa.accept_17_5_14_9_1_5104 5 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 167 264 (accept_3_4 4 167 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 167 264 (Polychromatic418967fa.accept_10_3_7_4_1_584 3 167 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 167 264
  (Polychromatic418967fa.accept_9_2_5_3_1_37 2 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 167 264 (accept_3_4 1 167 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 167
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 99
  166 264 (Eq.refl Bool.true) (allA_succ_of_gcd 98 166 264 2 49 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 166 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 97 166 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 166 264 2 48 83 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 166 264 (accept_3_5 95
  166 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 166 264 2 47 83 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 166 264
  (Polychromatic418967fa.accept_21_9_19_12_1_10140 93 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 92 166 264 2 46 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 91 166 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 91 166 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 166 264 2 45 83 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 166 264 (accept_3_5 89 166 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 166 264 2 44 83 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 166 264
  (Polychromatic418967fa.accept_9_6_4_3_1_203 87 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 166 264 2 43 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 166 264 (Polychromatic418967fa.accept_10_5_6_4_1_64 85 166 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 166 264 2 42 83 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 166 264 (accept_3_5 83 166 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 166 264 2 41 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 166 264 (Polychromatic418967fa.accept_15_6_1_9_1_1476
  81 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 166 264 2 40 83 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 166 264
  (Polychromatic418967fa.accept_9_7_4_3_1_204 79 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 166 264 2 39 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 166 264 (accept_3_5 77 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 166 264 2 38 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 166 264 (Polychromatic418967fa.accept_10_5_6_4_1_64 75 166 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 166 264 2 37 83 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 166 264
  (Polychromatic418967fa.accept_9_1_4_3_1_201 73 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 166 264 2 36 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 166 264 (accept_3_5 71 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 166 264 2 35 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 166 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 69 166 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 166 264 2 34 83 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 166 264
  (Polychromatic418967fa.accept_15_7_1_9_1_1500 67 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 166 264 2 33 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 166 264 (accept_3_5 65 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 166 264 2 32 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 166 264 (Polychromatic418967fa.accept_13_11_10_4_1_1565 63 166 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 166 264 2 31 83 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 166 264
  (Polychromatic418967fa.accept_9_7_4_3_1_204 61 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 166 264 2 30 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 166 264 (accept_3_5 59 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 166 264 2 29 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 166 264 (Polychromatic418967fa.accept_13_5_10_4_1_1564 57 166 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 166 264 2 28 83 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 166 264
  (Polychromatic418967fa.accept_9_1_4_3_1_201 55 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 166 264 2 27 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 166 264 (accept_3_5 53 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 166 264 2 26 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 166 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 51 166 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 166 264 2 25 83 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 166 264
  (Polychromatic418967fa.accept_19_11_14_17_1_6607 49 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 48 166 264 2 24 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 47 166 264 (accept_3_5 47 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 166 264 2 23 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 166 264 (Polychromatic418967fa.accept_10_5_6_4_1_64 45 166 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 166 264 2 22 83 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 166 264
  (Polychromatic418967fa.accept_9_7_4_3_1_204 43 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 166 264 2 21 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 166 264 (accept_3_5 41 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 166 264 2 20 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 166 264 (Polychromatic418967fa.accept_17_5_13_9_1_9018 39 166 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 166 264 2 19 83 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 166 264
  (Polychromatic418967fa.accept_9_1_4_3_1_201 37 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 166 264 2 18 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 166 264 (accept_3_5 35 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 166 264 2 17 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 166 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 33 166 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 166 264 2 16 83 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 166 264
  (Polychromatic418967fa.accept_13_5_10_4_1_1564 31 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 166 264 2 15 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 166 264 (accept_3_5 29 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 166 264 2 14 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 27 166 264 (Polychromatic418967fa.accept_13_1_10_4_1_954 27 166 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 166 264 2 13 83 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 166 264
  (Polychromatic418967fa.accept_9_7_4_3_1_204 25 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 166 264 2 12 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 166 264 (accept_3_5 23 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 166 264 2 11 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 166 264 (Polychromatic418967fa.accept_13_8_10_4_1_2270 21 166 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 166 264 2 10 83 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 166 264
  (Polychromatic418967fa.accept_9_1_4_3_1_201 19 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 166 264 2 9 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 166 264 (accept_3_5 17 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 166 264 2 8 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 15 166 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 15 166 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 166 264 2 7 83 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 166 264
  (Polychromatic418967fa.accept_26_13_10_4_1_8797 13 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 166 264 2 6 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 166 264 (accept_3_5 11 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 166 264 2 5 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 166 264 (Polychromatic418967fa.accept_18_9_4_12_1_3209 9 166 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 166 264 2 4 83 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 166 264
  (Polychromatic418967fa.accept_9_7_4_3_1_204 7 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 166 264 2 3 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 166 264 (accept_3_5 5 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 166
  264 2 2 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3
  166 264 (Polychromatic418967fa.accept_19_3_14_17_1_6603 3 166 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 2 166 264 2 1 83 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 1 166 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 1 166 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 166
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 100
  165 264 (Eq.refl Bool.true) (allA_succ_of_gcd 99 165 264 33 3 5 8 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 165 264 (Polychromatic418967fa.accept_13_7_9_4_1_918 98 165 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 165 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 97 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 165 264 3 32 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 165 264 (Polychromatic418967fa.accept_20_15_5_4_1_4566 95 165 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 165 264
  (Polychromatic418967fa.accept_19_18_13_17_1_9517 94 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 93 165 264 3 31 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 92 165 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 92 165 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 165 264
  (Polychromatic418967fa.accept_10_1_5_4_1_276 91 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 165 264 3 30 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 165 264 (Polychromatic418967fa.accept_10_9_5_4_1_966 89 165 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 165 264 11 8 15 24 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 165 264 3 29 55 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 165 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 86 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 165 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 85 165 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 165 264 3 28 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 165 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 83
  165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 165 264
  (Polychromatic418967fa.accept_17_14_12_9_1_2774 82 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 81 165 264 3 27 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 80 165 264 (Polychromatic418967fa.accept_18_8_3_12_1_3247 80 165 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 165 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 79 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 165 264 3 26 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 77 165 264 11 7 15 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 76 165 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 76 165 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 165 264 3 25 55 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 165 264
  (Polychromatic418967fa.accept_18_2_3_12_1_1155 74 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 165 264 (Polychromatic418967fa.accept_13_8_9_4_1_1552 73 165 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 165 264 3 24 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 165 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 71
  165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 165 264
  (Polychromatic418967fa.accept_13_5_9_4_1_441 70 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 165 264 3 23 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 165 264 (Polychromatic418967fa.accept_16_4_5_8_1_2425 68 165 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 165 264
  (Polychromatic418967fa.accept_16_3_5_8_1_4543 67 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 165 264 33 2 5 8 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 65 165 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 65 165 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 165 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 64 165 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 165 264 3 21 55 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 165 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 62 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 165 264 (Polychromatic418967fa.accept_10_1_5_4_1_276 61 165 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 165 264 3 20 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 165 264 (Polychromatic418967fa.accept_10_9_5_4_1_966
  59 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 165 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 58 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 165 264 3 19 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 165 264 (Polychromatic418967fa.accept_10_6_5_4_1_571 56 165 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 55 165 264 11 5 15 24 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 54 165 264 3 18 55 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 165 264
  (Polychromatic418967fa.accept_19_15_13_17_1_5172 53 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 165 264 (Polychromatic418967fa.accept_16_4_5_8_1_2425 52 165 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 165 264 3 17 55 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 165 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 50 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 165 264 (Polychromatic418967fa.accept_10_9_5_4_1_966 49 165 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 165 264 3 16 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 165 264 (Polychromatic418967fa.accept_13_8_9_4_1_1552
  47 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 165 264
  (Polychromatic418967fa.accept_10_6_5_4_1_571 46 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 165 264 3 15 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 44 165 264 11 4 15 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 43 165 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 43 165 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 165 264 3 14 55 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 165 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 41 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 165 264 (Polychromatic418967fa.accept_21_19_18_12_1_10350 40 165 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 165 264 3 13 55 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 165 264
  (Polychromatic418967fa.accept_17_4_12_9_1_6379 38 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 165 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 37 165 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 165 264 3 12 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 165 264 (Polychromatic418967fa.accept_16_3_5_8_1_4543
  35 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 165 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 34 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 165 264 33 1 5 8 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 32 165 264 (Polychromatic418967fa.accept_13_6_9_4_1_2288 32 165 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 165 264 (Polychromatic418967fa.accept_10_1_5_4_1_276 31 165
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 165 264 3 10 55 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 165 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 29 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 165 264 (Polychromatic418967fa.accept_16_12_5_8_1_2492 28 165 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 165 264 3 9 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 165 264 (Polychromatic418967fa.accept_10_6_5_4_1_571
  26 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 165 264
  (Polychromatic418967fa.accept_18_7_3_12_1_3241 25 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 165 264 3 8 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 165 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 23 165 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 165 264 11 2 15 24 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 165 264 3 7 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 165 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 20
  165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 165 264
  (Polychromatic418967fa.accept_10_9_5_4_1_966 19 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 165 264 3 6 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 165 264 (Polychromatic418967fa.accept_23_17_4_11_1_6167 17 165 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 165 264 (Polychromatic418967fa.accept_7_2_4_5_1_313
  16 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 165 264 3 5 55 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 165 264
  (Polychromatic418967fa.accept_17_14_12_9_1_2774 14 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 165 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 13 165 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 165 264 3 4 55 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 11 165 264 11 1 15 24 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 10 165 264
  (Polychromatic418967fa.accept_20_10_5_4_1_7511 10 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 165 264 3 3 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 165 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 8 165 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 165 264 (Polychromatic418967fa.accept_13_7_9_4_1_918 7 165 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 165 264 3 2 55 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 165 264
  (Polychromatic418967fa.accept_13_5_9_4_1_441 5 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 165 264 (Polychromatic418967fa.accept_16_4_5_8_1_2425 4 165 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 165 264 3 1 55 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 165 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 2 165 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 165 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 1 165 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 165 264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 101 164 264 (Eq.refl Bool.true) (allA_succ_of_gcd 100 164 264 4 25 41 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 164 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 99 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 164 264 2 49 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 164 264 (accept_3_4 97 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 164 264 4 24 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 164 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 95 164 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 164 264 2 47 82 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 164 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 93 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 164 264 4 23 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 164 264 (accept_3_4 91 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 164 264 2 45 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 164 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 89 164 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 164 264 4 22 41 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 164 264
  (Polychromatic418967fa.accept_9_6_2_3_1_771 87 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 164 264 2 43 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 164 264 (accept_3_4 85 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 164 264 4 21 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 164 264 (Polychromatic418967fa.accept_15_8_14_9_1_4216 83 164 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 164 264 2 41 82 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 164 264
  (Polychromatic418967fa.accept_15_6_14_9_1_1471 81 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 164 264 4 20 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 164 264 (accept_3_4 79 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 164 264 2 39 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 164 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 77 164 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 164 264 4 19 41 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 164 264
  (Polychromatic418967fa.accept_13_10_8_4_1_3098 75 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 164 264 2 37 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 164 264 (accept_3_4 73 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 164 264 4 18 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 164 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 71 164 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 164 264 2 35 82 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 164 264
  (Polychromatic418967fa.accept_9_6_2_3_1_771 69 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 164 264 4 17 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 164 264 (accept_3_4 67 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 164 264 2 33 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 164 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 65 164 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 164 264 4 16 41 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 164 264
  (Polychromatic418967fa.accept_13_11_8_4_1_3950 63 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 164 264 2 31 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 164 264 (accept_3_4 61 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 164 264 4 15 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 164 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 59 164 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 164 264 2 29 82 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 164 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 57 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 164 264 4 14 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 164 264 (accept_3_4 55 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 164 264 2 27 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 164 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 53 164 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 164 264 4 13 41 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 164 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 51 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 164 264 2 25 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 164 264 (accept_3_4 49 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 164 264 4 12 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 164 264 (Polychromatic418967fa.accept_14_5_10_12_1_1454 47 164 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 164 264 2 23 82 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 164 264
  (Polychromatic418967fa.accept_16_13_4_8_1_4557 45 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 164 264 4 11 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 164 264 (accept_3_4 43 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 164 264 2 21 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 164 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 41 164 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 164 264 4 10 41 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 164 264
  (Polychromatic418967fa.accept_16_7_4_8_1_2487 39 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 164 264 2 19 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 164 264 (accept_3_4 37 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 164 264 4 9 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 164 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 35 164 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 164 264 2 17 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 164 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 33
  164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 164 264 4 8 41 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 164 264 (accept_3_4 31
  164 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 164 264 2 15 82 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 164 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 29 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 164 264 4 7 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 164 264 (Polychromatic418967fa.accept_15_12_14_9_1_778 27 164 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 164 264 2 13 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 164 264 (accept_3_4 25 164 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 24 164 264 4 6 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 164 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 23 164 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 164 264 2 11 82 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 164 264
  (Polychromatic418967fa.accept_15_6_14_9_1_1471 21 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 164 264 4 5 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 164 264 (accept_3_4 19 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18
  164 264 2 9 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 164 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 17 164 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 164 264 4 4 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 164 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 15
  164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 164 264 2 7 82 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 164 264 (accept_3_4 13
  164 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 164 264 4 3 41 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 164 264
  (Polychromatic418967fa.accept_13_11_8_4_1_3950 11 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 164 264 2 5 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 164 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 9 164 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 164 264 4 2 41 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 164 264 (accept_3_4 7 164 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 6 164 264 2 3 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 164 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 5 164 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 164 264 4 1 41 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 164 264
  (Polychromatic418967fa.accept_16_3_4_8_1_3450 3 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 164 264 2 1 82 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 164 264 (accept_3_4 1 164 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 164
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  102 163 264 (Eq.refl Bool.true) (allA_succ_of_accept 101 163 264 (accept_3_5 101 163 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 163 264 (Polychromatic418967fa.accept_13_9_7_4_1_953 100 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 163 264
  (Polychromatic418967fa.accept_10_9_3_4_1_985 99 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 163 264 (accept_3_5 98 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 163 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 97 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 163 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 96 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 163 264 (accept_3_5 95 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 163 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 94 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 163 264
  (Polychromatic418967fa.accept_15_3_13_9_1_3196 93 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 163 264 (accept_3_5 92 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 163 264 (Polychromatic418967fa.accept_14_7_9_12_1_3975 91 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 163 264 (Polychromatic418967fa.accept_13_12_7_4_1_3124 90 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 163 264 (accept_3_5 89 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 163 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 88 163 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 163 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 87 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 163 264 (accept_3_5 86 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 163 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 85 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 163 264 (Polychromatic418967fa.accept_13_6_7_4_1_2264 84 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 163 264 (accept_3_5 83 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 163 264 (Polychromatic418967fa.accept_15_7_13_9_1_1466 82 163
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 163 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 81 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 163 264 (accept_3_5 80 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 163 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 79 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 163 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 78 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 163 264 (accept_3_5 77 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 163 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 76 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 163 264
  (Polychromatic418967fa.accept_13_10_7_4_1_2262 75 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 163 264 (accept_3_5 74 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 163 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 73 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 163 264 (Polychromatic418967fa.accept_21_9_16_12_1_4050 72 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 163 264 (accept_3_5 71 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 163 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 70 163 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 163 264
  (Polychromatic418967fa.accept_9_6_1_3_1_191 69 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 163 264 (accept_3_5 68 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 163 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 67 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 163 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 66 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 163 264 (accept_3_5 65 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 163 264 (Polychromatic418967fa.accept_13_12_7_4_1_3124 64 163 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 163 264
  (Polychromatic418967fa.accept_13_11_7_4_1_1561 63 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 163 264 (accept_3_5 62 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 163 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 61 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 163 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 60 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 163 264 (accept_3_5 59 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 163 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 58 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 163 264
  (Polychromatic418967fa.accept_10_7_3_4_1_978 57 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 163 264 (accept_3_5 56 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 163 264 (Polychromatic418967fa.accept_13_3_7_4_1_435 55 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 163 264 (Polychromatic418967fa.accept_17_3_10_9_1_8970 54 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 163 264 (accept_3_5 53 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 163 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 52 163 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 163 264
  (Polychromatic418967fa.accept_9_6_1_3_1_191 51 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 163 264 (accept_3_5 50 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 163 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 49 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 163 264 (Polychromatic418967fa.accept_13_9_7_4_1_953 48 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 163 264 (accept_3_5 47 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 163 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 46 163 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 163 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 45 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 163 264 (accept_3_5 44 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 163 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 43 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 163 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 42 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 163 264 (accept_3_5 41 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 163 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 40 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 163 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 39 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 163 264 (accept_3_5 38 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 163 264 (Polychromatic418967fa.accept_10_7_3_4_1_978 37 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 163 264 (Polychromatic418967fa.accept_13_10_7_4_1_2262 36 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 163 264 (accept_3_5 35 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 163 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 34 163 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 163 264
  (Polychromatic418967fa.accept_9_6_1_3_1_191 33 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 163 264 (accept_3_5 32 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 163 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 31 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 163 264 (Polychromatic418967fa.accept_17_13_10_9_1_946 30 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 163 264 (accept_3_5 29 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 163 264 (Polychromatic418967fa.accept_16_12_3_8_1_5729 28 163
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 163 264
  (Polychromatic418967fa.accept_10_7_3_4_1_978 27 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 163 264 (accept_3_5 26 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 163 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 25 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 163 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 24 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 163 264 (accept_3_5 23 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 163 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 22 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 163 264
  (Polychromatic418967fa.accept_14_7_9_12_1_3975 21 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 163 264 (accept_3_5 20 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 163 264 (Polychromatic418967fa.accept_10_9_3_4_1_985 19 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 163 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 18 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 163 264 (accept_3_5 17 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 163 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 16 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 163 264
  (Polychromatic418967fa.accept_9_6_1_3_1_191 15 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 163 264 (accept_3_5 14 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 163 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 13 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 163 264 (Polychromatic418967fa.accept_13_12_7_4_1_3124 12 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 163 264 (accept_3_5 11 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 163 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 10 163 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 163 264
  (Polychromatic418967fa.accept_10_9_3_4_1_985 9 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 163 264 (accept_3_5 8 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  163 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 7 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 163 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 6 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 163 264 (accept_3_5 5 163 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 163 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 4 163 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 163 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 3 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 163 264 (accept_3_5 2 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  163 264 (Polychromatic418967fa.accept_17_1_10_9_1_3884 1 163 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 163
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  103 162 264 (Eq.refl Bool.true) (allA_succ_of_gcd 102 162 264 6 17 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 162 264 (Polychromatic418967fa.accept_7_3_1_5_1_44
  101 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 162 264 2 50 81 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 99 162 264 3 33 54
  88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 98 162 264 2 49
  81 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 162 264
  (Polychromatic418967fa.accept_7_6_1_5_1_322 97 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 162 264 6 16 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 162 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 95 162 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 162 264 2 47 81 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 93 162 264 3 31 54 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 92 162 264 2 46 81 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 162 264
  (Polychromatic418967fa.accept_19_15_10_17_1_3859 91 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 90 162 264 6 15 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 89 162 264 (Polychromatic418967fa.accept_13_11_6_4_1_3121 89 162 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 162 264 2 44 81 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 162 264 3 29 54 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 162 264 2 43 81 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 162 264
  (Polychromatic418967fa.accept_13_7_6_4_1_933 85 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 162 264 6 14 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 162 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 83 162 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 162 264 2 41 81 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 162 264 3 27 54 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 162 264 2 40 81 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 162 264
  (Polychromatic418967fa.accept_15_4_12_9_1_773 79 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 162 264 6 13 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 162 264 (Polychromatic418967fa.accept_10_7_2_4_1_569 77 162 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 162 264 2 38 81 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 162 264 3 25 54 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 162 264 2 37 81 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 162 264
  (Polychromatic418967fa.accept_7_3_1_5_1_44 73 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 162 264 6 12 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 162 264 (Polychromatic418967fa.accept_21_8_15_12_1_5474 71 162 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 162 264 2 35 81 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 162 264 3 23 54 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 162 264 2 34 81 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 162 264
  (Polychromatic418967fa.accept_7_4_1_5_1_540 67 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 162 264 6 11 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 162 264 (Polychromatic418967fa.accept_15_5_12_9_1_2253 65 162 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 162 264 2 32 81 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 162 264 3 21 54 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 162 264 2 31 81 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 162 264
  (Polychromatic418967fa.accept_13_9_6_4_1_2243 61 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 162 264 6 10 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 162 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 59 162 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 162 264 2 29 81 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 162 264 3 19 54 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 162 264 2 28 81 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 162 264
  (Polychromatic418967fa.accept_7_6_1_5_1_322 55 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 162 264 6 9 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 162 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 53 162 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 162 264 2 26 81 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 162 264 3 17 54 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 162 264 2 25 81 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 162 264
  (Polychromatic418967fa.accept_13_10_6_4_1_1583 49 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 162 264 6 8 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 162 264 (Polychromatic418967fa.accept_10_7_2_4_1_569 47 162 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 162 264 2 23 81 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 162 264 3 15 54 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 162 264 2 22 81 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 162 264
  (Polychromatic418967fa.accept_21_1_15_12_1_4007 43 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 42 162 264 6 7 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 41 162 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 41 162 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 162 264 2 20 81 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 162 264 3 13 54 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 162 264 2 19 81 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 162 264
  (Polychromatic418967fa.accept_10_7_2_4_1_569 37 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 162 264 6 6 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 162 264 (Polychromatic418967fa.accept_13_9_6_4_1_2243 35 162 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 162 264 2 17 81 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 162 264 3 11 54 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 162 264 2 16 81 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 162 264
  (Polychromatic418967fa.accept_7_3_1_5_1_44 31 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 162 264 6 5 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 162 264 (Polychromatic418967fa.accept_15_14_12_9_1_3216 29 162 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 162 264 2 14 81 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 162 264 3 9 54 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 162 264 2 13 81 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 162 264
  (Polychromatic418967fa.accept_7_4_1_5_1_540 25 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 162 264 6 4 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 162 264 (Polychromatic418967fa.accept_13_10_6_4_1_1583 23 162 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 162 264 2 11 81 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 162 264 3 7 54 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 162 264 2 10 81 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 162 264
  (Polychromatic418967fa.accept_15_4_12_9_1_773 19 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 162 264 6 3 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 162 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 17 162 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 162 264 2 8 81 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 162 264 3 5 54 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 162 264 2 7 81 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 162 264
  (Polychromatic418967fa.accept_7_6_1_5_1_322 13 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 162 264 6 2 27 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 162 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 11 162 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 162 264 2 5 81 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 162 264 3 3 54 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 162 264 2 4 81 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 162 264 (Polychromatic418967fa.accept_10_7_2_4_1_569 7
  162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 162 264 6 1 27 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 162 264
  (Polychromatic418967fa.accept_13_5_6_4_1_1582 5 162 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 4 162 264 2 2 81 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 3 162 264 3 1 54 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 2 162 264 2 1 81 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 162 264 (Polychromatic418967fa.accept_19_1_10_17_1_5188 1 162 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 162
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  104 161 264 (Eq.refl Bool.true) (allA_succ_of_accept 103 161 264 (accept_3_4 103 161 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 161 264 (Polychromatic418967fa.accept_19_7_9_17_1_2638 102 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 161 264
  (Polychromatic418967fa.accept_9_2_8_3_1_181 101 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 161 264 (accept_3_4 100 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 161 264 (Polychromatic418967fa.accept_18_9_17_12_1_462 99 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 161 264 (Polychromatic418967fa.accept_27_17_26_21_1_14183 98 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 161 264 (accept_3_4 97 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 161 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 96 161 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 161 264
  (Polychromatic418967fa.accept_9_5_8_3_1_437 95 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 161 264 (accept_3_4 94 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 161 264 (Polychromatic418967fa.accept_13_2_5_4_1_3926 93 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 161 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 92 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 161 264 (accept_3_4 91 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 161 264 (Polychromatic418967fa.accept_13_12_5_4_1_3133 90 161 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 161 264
  (Polychromatic418967fa.accept_14_5_7_12_1_4006 89 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 161 264 (accept_3_4 88 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 161 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 87 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 161 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 86 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 161 264 (accept_3_4 85 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 161 264 (Polychromatic418967fa.accept_13_6_5_4_1_3924 84 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 161 264
  (Polychromatic418967fa.accept_9_2_8_3_1_181 83 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 161 264 (accept_3_4 82 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 161 264 (Polychromatic418967fa.accept_15_6_11_9_1_3215 81 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 161 264 (Polychromatic418967fa.accept_13_2_5_4_1_3926 80 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 161 264 (accept_3_4 79 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 161 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 78 161 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 161 264
  (Polychromatic418967fa.accept_9_5_8_3_1_437 77 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 161 264 (accept_3_4 76 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 161 264 (Polychromatic418967fa.accept_10_5_1_4_1_1444 75 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 161 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 74 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 161 264 (accept_3_4 73 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 161 264 (Polychromatic418967fa.accept_14_2_7_12_1_1485 72 161 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 161 264
  (Polychromatic418967fa.accept_13_6_5_4_1_3924 71 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 161 264 (accept_3_4 70 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 161 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 69 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 161 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 68 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 161 264 (accept_3_4 67 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 161 264 (Polychromatic418967fa.accept_13_1_5_4_1_463 66 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 161 264
  (Polychromatic418967fa.accept_9_2_8_3_1_181 65 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 161 264 (accept_3_4 64 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 161 264 (Polychromatic418967fa.accept_16_15_1_8_1_1585 63 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 161 264 (Polychromatic418967fa.accept_13_10_5_4_1_3107 62 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 161 264 (accept_3_4 61 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 161 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 60 161 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 161 264
  (Polychromatic418967fa.accept_9_5_8_3_1_437 59 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 161 264 (accept_3_4 58 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 161 264 (Polychromatic418967fa.accept_10_7_1_4_1_1447 57 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 161 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 56 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 161 264 (accept_3_4 55 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 161 264 (Polychromatic418967fa.accept_13_2_5_4_1_3926 54 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 161 264
  (Polychromatic418967fa.accept_13_1_5_4_1_463 53 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 161 264 (accept_3_4 52 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 161 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 51 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 161 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 50 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 161 264 (accept_3_4 49 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 161 264 (Polychromatic418967fa.accept_13_9_5_4_1_1591 48 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 161 264
  (Polychromatic418967fa.accept_9_2_8_3_1_181 47 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 161 264 (accept_3_4 46 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 161 264 (Polychromatic418967fa.accept_10_5_1_4_1_1444 45 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 161 264 (Polychromatic418967fa.accept_14_2_7_12_1_1485 44 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 161 264 (accept_3_4 43 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 161 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 42 161 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 161 264
  (Polychromatic418967fa.accept_9_5_8_3_1_437 41 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 161 264 (accept_3_4 40 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 161 264 (Polychromatic418967fa.accept_16_7_1_8_1_5796 39 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 161 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 38 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 161 264 (accept_3_4 37 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 161 264 (Polychromatic418967fa.accept_13_10_5_4_1_3107 36 161 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 161 264
  (Polychromatic418967fa.accept_10_5_1_4_1_1444 35 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 161 264 (accept_3_4 34 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 161 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 33 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 161 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 32 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 161 264 (accept_3_4 31 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 161 264 (Polychromatic418967fa.accept_14_2_7_12_1_1485 30 161 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 161 264
  (Polychromatic418967fa.accept_9_2_8_3_1_181 29 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 161 264 (accept_3_4 28 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 161 264 (Polychromatic418967fa.accept_10_7_1_4_1_1447 27 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 161 264 (Polychromatic418967fa.accept_19_7_9_17_1_2638 26 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 161 264 (accept_3_4 25 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 161 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 24 161 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 161 264
  (Polychromatic418967fa.accept_9_5_8_3_1_437 23 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 161 264 (accept_3_4 22 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 161 264 (Polychromatic418967fa.accept_15_6_11_9_1_3215 21 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 161 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 20 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 161 264 (accept_3_4 19 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 161 264 (Polychromatic418967fa.accept_17_1_8_9_1_1810 18 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 161 264
  (Polychromatic418967fa.accept_10_7_1_4_1_1447 17 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 161 264 (accept_3_4 16 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 161 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 161 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 14 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 161 264 (accept_3_4 13 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 161 264 (Polychromatic418967fa.accept_13_12_5_4_1_3133 12 161 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 161 264
  (Polychromatic418967fa.accept_9_2_8_3_1_181 11 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 161 264 (accept_3_4 10 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  161 264 (Polychromatic418967fa.accept_13_9_5_4_1_1591 9 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 161 264 (Polychromatic418967fa.accept_19_8_9_17_1_5151 8 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 161 264 (accept_3_4 7 161 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 161 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 6 161 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 161 264
  (Polychromatic418967fa.accept_9_5_8_3_1_437 5 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 161 264 (accept_3_4 4 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  161 264 (Polychromatic418967fa.accept_20_3_1_4_1_7654 3 161 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 161 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 2 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 161 264 (accept_3_4 1 161 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 161
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 105 160 264 (Eq.refl Bool.true) (allA_succ_of_gcd 104 160 264 8 13 20 33 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 160 264
  (Polychromatic418967fa.accept_9_4_7_3_1_43 103 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 160 264 2 51 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 160 264 (accept_3_5 101 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 160 264 4 25 40 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 160 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 99 160 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 160 264 2 49 80 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 160 264
  (Polychromatic418967fa.accept_14_13_6_12_1_3126 97 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 96 160 264 8 12 20 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 95 160 264 (accept_3_5 95 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 160 264 2 47 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 160 264 (Polychromatic418967fa.accept_15_3_10_9_1_769 93 160 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 160 264 4 23 40 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 160 264
  (Polychromatic418967fa.accept_9_1_7_3_1_41 91 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 160 264 2 45 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 160 264 (accept_3_5 89 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 160 264 8 11 20 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 160 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 87 160 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 160 264 2 43 80 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 160 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 85 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 160 264 4 21 40 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 160 264 (accept_3_5 83 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 160 264 2 41 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 160 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 81 160 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 160 264 8 10 20 33 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 160 264
  (Polychromatic418967fa.accept_15_4_10_9_1_4298 79 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 160 264 2 39 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 160 264 (accept_3_5 77 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 160 264 4 19 40 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 160 264 (Polychromatic418967fa.accept_28_19_20_12_1_12174 75 160 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 160 264 2 37 80 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 160 264
  (Polychromatic418967fa.accept_9_1_7_3_1_41 73 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 160 264 8 9 20 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 160 264 (accept_3_5 71 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70
  160 264 2 35 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 69 160 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 69 160 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 160 264 4 17 40 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 160 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 67
  160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 160 264 2 33 80 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 160 264 (accept_3_5 65
  160 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 160 264 8 8 20 33 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 160 264
  (Polychromatic418967fa.accept_15_3_10_9_1_769 63 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 160 264 2 31 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 160 264 (Polychromatic418967fa.accept_15_1_10_9_1_1495 61 160 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 160 264 4 15 40 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 160 264 (accept_3_5 59 160 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 160 264 2 29 80 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 160 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 57 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 160 264 8 7 20 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 55 160 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 55 160 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 160 264 2 27 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 160 264 (accept_3_5 53 160 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 52 160 264 4 13 40 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 160 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 51 160 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 160 264 2 25 80 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 160 264
  (Polychromatic418967fa.accept_9_4_7_3_1_43 49 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 160 264 8 6 20 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 160 264 (accept_3_5 47 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46
  160 264 2 23 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 45 160 264 (Polychromatic418967fa.accept_18_9_16_12_1_1143 45 160 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 160 264 4 11 40 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 160 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 43 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 160 264 2 21 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 160 264 (accept_3_5 41 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 160 264 8 5 20 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 39 160 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 39 160 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 160 264 2 19 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 160 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 37
  160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 160 264 4 9 40 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 160 264 (accept_3_5 35
  160 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 160 264 2 17 80 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 160 264
  (Polychromatic418967fa.accept_9_6_7_3_1_436 33 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 160 264 8 4 20 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 31 160 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 31 160 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 160 264 2 15 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 160 264 (accept_3_5 29 160 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 28 160 264 4 7 40 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 160 264 (Polychromatic418967fa.accept_14_13_6_12_1_3126 27 160
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 160 264 2 13 80 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 160 264
  (Polychromatic418967fa.accept_7_4_6_5_1_141 25 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 160 264 8 3 20 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 160 264 (accept_3_5 23 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22
  160 264 2 11 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 21 160 264 (Polychromatic418967fa.accept_25_21_10_14_1_16164 21 160 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 160 264 4 5 40 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 160 264
  (Polychromatic418967fa.accept_9_1_7_3_1_41 19 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 160 264 2 9 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 160 264 (accept_3_5 17 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 160 264 8 2 20 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 15 160 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 15 160 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 160 264 2 7 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 160 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 13
  160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 160 264 4 3 40 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 160 264 (accept_3_5 11
  160 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 160 264 2 5 80 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 160 264
  (Polychromatic418967fa.accept_18_9_16_12_1_1143 9 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 160 264 8 1 20 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 160 264 (Polychromatic418967fa.accept_23_7_22_11_1_6274 7 160 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 160 264 2 3 80 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 160 264 (accept_3_5 5 160 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 4 160 264 4 1 40 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 160 264 (Polychromatic418967fa.accept_15_3_10_9_1_769 3 160 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 160 264 2 1 80 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 160 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 1 160 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 160
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 106 159 264 (Eq.refl Bool.true) (allA_succ_of_gcd 105 159 264 3 35 53 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 104 159 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 104 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 159 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 103 159 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 159 264 3 34 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 159 264 (Polychromatic418967fa.accept_9_2_6_3_1_178
  101 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 159 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 100 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 99 159 264 3 33 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 98 159 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 98 159 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 159 264 (Polychromatic418967fa.accept_9_7_6_3_1_456
  97 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 159 264 3 32 53 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 159 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 95 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 159 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 94 159 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 159 264 3 31 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 159 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 92
  159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 159 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 91 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 159 264 3 30 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 159 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 89 159 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 159 264 (Polychromatic418967fa.accept_9_7_6_3_1_456
  88 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 159 264 3 29 53 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 159 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 86 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 159 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 85 159 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 159 264 3 28 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 159 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 83
  159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 159 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 82 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 159 264 3 27 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 159 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 80 159 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 159 264 (Polychromatic418967fa.accept_9_7_6_3_1_456
  79 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 159 264 3 26 53 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 159 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 77 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 159 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 76 159 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 159 264 3 25 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 159 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 74
  159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 159 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 73 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 159 264 3 24 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 159 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 71 159 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 159 264 (Polychromatic418967fa.accept_9_7_6_3_1_456
  70 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 159 264 3 23 53 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 159 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 68 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 159 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 67 159 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 159 264 3 22 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 159 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 65
  159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 159 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 64 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 159 264 3 21 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 159 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 62 159 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 159 264 (Polychromatic418967fa.accept_9_7_6_3_1_456
  61 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 159 264 3 20 53 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 159 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 59 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 159 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 58 159 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 159 264 3 19 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 159 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 56
  159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 159 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 55 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 159 264 3 18 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 159 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 53 159 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 159 264 (Polychromatic418967fa.accept_9_7_6_3_1_456
  52 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 159 264 3 17 53 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 159 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 50 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 159 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 49 159 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 159 264 3 16 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 159 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 47
  159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 159 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 46 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 159 264 3 15 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 159 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 44 159 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 159 264 (Polychromatic418967fa.accept_9_7_6_3_1_456
  43 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 159 264 3 14 53 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 159 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 41 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 159 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 40 159 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 159 264 3 13 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 159 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 38
  159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 159 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 37 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 159 264 3 12 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 159 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 35 159 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 159 264 (Polychromatic418967fa.accept_9_7_6_3_1_456
  34 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 159 264 3 11 53 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 159 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 32 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 159 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 31 159 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 159 264 3 10 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 159 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 29
  159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 159 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 28 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 159 264 3 9 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 159 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 26 159 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 159 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 25 159 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 159 264 3 8 53 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 159 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 23 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 159 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 22 159 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 159 264 3 7 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 159 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 20
  159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 159 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 19 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 159 264 3 6 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 159 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 17 159 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 159 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 16 159 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 159 264 3 5 53 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 159 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 14 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 159 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 13 159 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 159 264 3 4 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 159 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 11
  159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 159 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 10 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 159 264 3 3 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 159 264 (Polychromatic418967fa.accept_9_8_6_3_1_457 8 159 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 159 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 7 159 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 159 264 3 2 53 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 159 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 5 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 159 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 4 159 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 159 264 3 1 53 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 159 264 (Polychromatic418967fa.accept_9_2_6_3_1_178 2 159 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 159 264
  (Polychromatic418967fa.accept_9_1_6_3_1_177 1 159 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 159
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 107 158 264 (Eq.refl Bool.true) (allA_succ_of_gcd 106 158 264 2 53 79 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 158 264
  (Polychromatic418967fa.accept_9_6_5_3_1_205 105 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 158 264 2 52 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 158 264 (accept_3_4 103 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 158 264 2 51 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 158 264 (Polychromatic418967fa.accept_9_2_5_3_1_37 101 158 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 158 264 2 50 79 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 158 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 99 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 158 264 2 49 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 158 264 (accept_3_4 97 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 158 264 2 48 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 158 264 (Polychromatic418967fa.accept_25_20_8_14_1_9091 95 158 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 158 264 2 47 79 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 158 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 93 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 158 264 2 46 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 158 264 (accept_3_4 91 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 158 264 2 45 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 158 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 89 158 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 158 264 2 44 79 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 158 264
  (Polychromatic418967fa.accept_9_6_5_3_1_205 87 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 158 264 2 43 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 158 264 (accept_3_4 85 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 158 264 2 42 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 158 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 83 158 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 158 264 2 41 79 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 158 264
  (Polychromatic418967fa.accept_17_13_5_9_1_1762 81 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 158 264 2 40 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 158 264 (accept_3_4 79 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 158 264 2 39 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 158 264 (Polychromatic418967fa.accept_13_12_2_4_1_3131 77 158 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 158 264 2 38 79 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 158 264
  (Polychromatic418967fa.accept_17_7_5_9_1_7763 75 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 158 264 2 37 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 158 264 (accept_3_4 73 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 158 264 2 36 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 158 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 71 158 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 158 264 2 35 79 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 158 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 69 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 158 264 2 34 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 158 264 (accept_3_4 67 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 158 264 2 33 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 158 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 65 158 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 158 264 2 32 79 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 158 264
  (Polychromatic418967fa.accept_13_11_2_4_1_1590 63 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 158 264 2 31 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 158 264 (accept_3_4 61 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 158 264 2 30 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 158 264 (Polychromatic418967fa.accept_10_9_8_4_1_970 59 158 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 158 264 2 29 79 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 158 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 57 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 158 264 2 28 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 158 264 (accept_3_4 55 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 158 264 2 27 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 158 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 53 158 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 158 264 2 26 79 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 158 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 51 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 158 264 2 25 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 158 264 (accept_3_4 49 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 158 264 2 24 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 158 264 (Polychromatic418967fa.accept_9_2_5_3_1_37 47 158 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 158 264 2 23 79 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 158 264
  (Polychromatic418967fa.accept_13_6_2_4_1_923 45 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 158 264 2 22 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 158 264 (accept_3_4 43 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 158 264 2 21 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 158 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 41 158 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 158 264 2 20 79 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 158 264
  (Polychromatic418967fa.accept_10_9_8_4_1_970 39 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 158 264 2 19 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 158 264 (accept_3_4 37 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 158 264 2 18 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 158 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 35 158 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 158 264 2 17 79 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 158 264
  (Polychromatic418967fa.accept_9_6_5_3_1_205 33 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 158 264 2 16 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 158 264 (accept_3_4 31 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 158 264 2 15 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 158 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 29 158 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 158 264 2 14 79 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 158 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 27 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 158 264 2 13 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 158 264 (accept_3_4 25 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 158 264 2 12 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 158 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 23 158 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 158 264 2 11 79 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 158 264
  (Polychromatic418967fa.accept_18_3_14_12_1_1141 21 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 20 158 264 2 10 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 19 158 264 (accept_3_4 19 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 158 264 2 9 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 158 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 17 158 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 158 264 2 8 79 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 158 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 15 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 158 264 2 7 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 158 264 (accept_3_4 13 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 158 264 2 6 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 158 264 (Polychromatic418967fa.accept_9_2_5_3_1_37 11 158 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 158 264 2 5 79 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 158 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 9 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 158 264 2 4 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 158 264 (accept_3_4 7 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 158
  264 2 3 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  158 264 (Polychromatic418967fa.accept_13_5_2_4_1_3955 5 158 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 158 264 2 2 79 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 158 264 (Polychromatic418967fa.accept_15_3_8_9_1_795 3 158 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 158 264 2 1 79 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 158 264 (accept_3_4 1 158 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 158
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 108 157 264 (Eq.refl Bool.true) (allA_succ_of_accept 107 157 264 (accept_3_5 107 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 157 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 106 157
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 157 264
  (Polychromatic418967fa.accept_9_6_4_3_1_203 105 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 157 264 (accept_3_5 104 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 157 264 (Polychromatic418967fa.accept_10_3_7_4_1_584 103 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 157 264 (Polychromatic418967fa.accept_10_2_7_4_1_967 102 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 157 264 (accept_3_5 101 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 157 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 100 157
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 157 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 99 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 157 264 (accept_3_5 98 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 157 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 97 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 157 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 96 157 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 157 264 (accept_3_5 95 157 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 157 264 (Polychromatic418967fa.accept_13_3_1_4_1_945 94 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 157 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 93 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 157 264 (accept_3_5 92 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 157 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 91 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 157 264 (Polychromatic418967fa.accept_19_14_5_17_1_6542 90 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 157 264 (accept_3_5 89 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 157 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 88 157 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 157 264
  (Polychromatic418967fa.accept_9_6_4_3_1_203 87 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 157 264 (accept_3_5 86 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 157 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 85 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 157 264 (Polychromatic418967fa.accept_16_4_13_8_1_3424 84 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 157 264 (accept_3_5 83 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 157 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 82 157 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 157 264
  (Polychromatic418967fa.accept_10_1_7_4_1_968 81 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 157 264 (accept_3_5 80 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 157 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 79 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 157 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 78 157 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 157 264 (accept_3_5 77 157 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 157 264 (Polychromatic418967fa.accept_15_1_7_9_1_20 76 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 157 264
  (Polychromatic418967fa.accept_13_10_1_4_1_3103 75 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 157 264 (accept_3_5 74 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 157 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 73 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 157 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 72 157 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 157 264 (accept_3_5 71 157 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 157 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 70 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 157 264
  (Polychromatic418967fa.accept_9_6_4_3_1_203 69 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 157 264 (accept_3_5 68 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 157 264 (Polychromatic418967fa.accept_16_3_13_8_1_1594 67 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 157 264 (Polychromatic418967fa.accept_21_3_10_12_1_10278 66 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 157 264 (accept_3_5 65 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 157 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 64 157 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 157 264
  (Polychromatic418967fa.accept_10_3_7_4_1_584 63 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 157 264 (accept_3_5 62 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 157 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 61 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 157 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 60 157 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 157 264 (accept_3_5 59 157 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 157 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 58 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 157 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 57 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 157 264 (accept_3_5 56 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 157 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 55 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 157 264 (Polychromatic418967fa.accept_23_8_19_11_1_6256 54 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 157 264 (accept_3_5 53 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 157 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 52 157 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 157 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 51 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 157 264 (accept_3_5 50 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 157 264 (Polychromatic418967fa.accept_13_10_1_4_1_3103 49 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 157 264 (Polychromatic418967fa.accept_17_14_4_9_1_2792 48 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 157 264 (accept_3_5 47 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 157 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 46 157 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 157 264
  (Polychromatic418967fa.accept_19_7_5_17_1_3849 45 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 157 264 (accept_3_5 44 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 157 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 43 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 157 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 42 157 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 157 264 (accept_3_5 41 157 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 157 264 (Polychromatic418967fa.accept_19_2_5_17_1_3850 40 157 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 157 264
  (Polychromatic418967fa.accept_18_3_13_12_1_1138 39 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 157 264 (accept_3_5 38 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 157 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 37 157 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 157 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 36 157 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 157 264 (accept_3_5 35 157 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 157 264 (Polychromatic418967fa.accept_9_7_4_3_1_204
  34 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 157 264
  (Polychromatic418967fa.accept_9_6_4_3_1_203 33 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 157 264 (accept_3_5 32 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 157 264 (Polychromatic418967fa.accept_10_1_7_4_1_968 31 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 157 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 30 157 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 157 264 (accept_3_5 29 157 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 157 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 28 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 157 264
  (Polychromatic418967fa.accept_16_11_13_8_1_1578 27 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 157 264 (accept_3_5 26 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 157 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 25 157 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 157 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 24 157 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 157 264 (accept_3_5 23 157 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 157 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 22
  157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 157 264
  (Polychromatic418967fa.accept_10_1_7_4_1_968 21 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 157 264 (accept_3_5 20 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 157 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 19 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 157 264 (Polychromatic418967fa.accept_13_5_1_4_1_3966 18 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 157 264 (accept_3_5 17 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 157 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 16 157 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 157 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 15 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 157 264 (accept_3_5 14 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 157 264 (Polychromatic418967fa.accept_10_3_7_4_1_584 13 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 157 264 (Polychromatic418967fa.accept_10_2_7_4_1_967 12 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 157 264 (accept_3_5 11 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 157 264 (Polychromatic418967fa.accept_9_1_4_3_1_201 10 157 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 157 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 9 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 157 264 (accept_3_5 8 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  157 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 7 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 157 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 6 157 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 157 264 (accept_3_5 5 157 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 157 264 (Polychromatic418967fa.accept_16_4_13_8_1_3424 4 157 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 157 264
  (Polychromatic418967fa.accept_10_3_7_4_1_584 3 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 157 264 (accept_3_5 2 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  157 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 1 157 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 157
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 109 156 264 (Eq.refl Bool.true) (allA_succ_of_gcd 108 156 264 12 9 13 22 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 156 264
  (Polychromatic418967fa.accept_16_11_12_8_1_1592 107 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 106 156 264 2 53 78 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 105 156 264 3 35 52 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 104 156 264 4 26 39 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 156 264
  (Polychromatic418967fa.accept_16_7_12_8_1_2450 103 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 156 264 6 17 26 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 156 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 101 156 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 156 264 4 25 39 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 99 156 264 3 33 52 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 98 156 264 2 49 78 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 156 264
  (Polychromatic418967fa.accept_16_1_12_8_1_2405 97 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 156 264 12 8 13 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 156 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 95 156 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 156 264 2 47 78 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 93 156 264 3 31 52 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 92 156 264 4 23 39 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 156 264
  (Polychromatic418967fa.accept_14_7_2_12_1_1430 91 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 156 264 6 15 26 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 156 264 (Polychromatic418967fa.accept_15_14_6_9_1_2274 89 156 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 156 264 4 22 39 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 156 264 3 29 52 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 156 264 2 43 78 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 156 264
  (Polychromatic418967fa.accept_10_5_6_4_1_64 85 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 156 264 12 7 13 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 156 264 (Polychromatic418967fa.accept_16_3_12_8_1_808 83 156 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 156 264 2 41 78 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 156 264 3 27 52 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 156 264 4 20 39 66
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 156 264
  (Polychromatic418967fa.accept_15_4_6_9_1_2269 79 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 156 264 6 13 26 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 156 264 (Polychromatic418967fa.accept_14_7_2_12_1_1430 77 156 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 156 264 4 19 39 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 156 264 3 25 52 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 156 264 2 37 78 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 156 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 73 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 156 264 12 6 13 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 156 264 (Polychromatic418967fa.accept_15_11_6_9_1_3236 71 156 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 156 264 2 35 78 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 156 264 3 23 52 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 156 264 4 17 39 66
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 156 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 67 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 156 264 6 11 26 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 156 264 (Polychromatic418967fa.accept_10_5_6_4_1_64 65 156 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 156 264 4 16 39 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 156 264 3 21 52 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 156 264 2 31 78 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 156 264
  (Polychromatic418967fa.accept_15_1_6_9_1_254 61 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 156 264 12 5 13 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 156 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 59 156 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 156 264 2 29 78 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 156 264 3 19 52 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 156 264 4 14 39 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 156 264
  (Polychromatic418967fa.accept_10_5_6_4_1_64 55 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 156 264 6 9 26 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 156 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 53 156 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 156 264 4 13 39 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 156 264 3 17 52 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 156 264 2 25 78 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 156 264
  (Polychromatic418967fa.accept_14_7_2_12_1_1430 49 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 156 264 12 4 13 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 156 264 (Polychromatic418967fa.accept_16_15_12_8_1_4585 47 156 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 156 264 2 23 78 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 156 264 3 15 52 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 156 264 4 11 39 66
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 156 264
  (Polychromatic418967fa.accept_16_11_12_8_1_1592 43 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 42 156 264 6 7 26 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 41 156 264 (Polychromatic418967fa.accept_15_11_6_9_1_3236 41 156 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 156 264 4 10 39 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 156 264 3 13 52 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 156 264 2 19 78 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 156 264
  (Polychromatic418967fa.accept_16_5_12_8_1_2521 37 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 156 264 12 3 13 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 156 264 (Polychromatic418967fa.accept_10_5_6_4_1_64 35 156 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 156 264 2 17 78 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 156 264 3 11 52 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 156 264 4 8 39 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 156 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 31 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 156 264 6 5 26 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 156 264 (Polychromatic418967fa.accept_15_14_6_9_1_2274 29 156 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 156 264 4 7 39 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 156 264 3 9 52 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 156 264 2 13 78 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 156 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 25 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 156 264 12 2 13 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 156 264 (Polychromatic418967fa.accept_16_7_12_8_1_2450 23 156 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 156 264 2 11 78 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 156 264 3 7 52 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 156 264 4 5 39 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 156 264
  (Polychromatic418967fa.accept_15_4_6_9_1_2269 19 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 156 264 6 3 26 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 156 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 17 156 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 156 264 4 4 39 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 156 264 3 5 52 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 156 264 2 7 78 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 156 264
  (Polychromatic418967fa.accept_16_13_12_8_1_2451 13 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 156 264 12 1 13 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 156 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 11 156 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 156 264 2 5 78 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 156 264 3 3 52 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 156 264 4 2 39 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 156 264
  (Polychromatic418967fa.accept_14_7_2_12_1_1430 7 156 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 156 264 6 1 26 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 156 264 (Polychromatic418967fa.accept_10_5_6_4_1_64 5 156 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 156 264 4 1 39 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 156 264 3 1 52 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 156 264 2 1 78 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 156 264 (Polychromatic418967fa.accept_15_1_6_9_1_254 1 156 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 156
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 110 155 264 (Eq.refl Bool.true) (allA_succ_of_accept 109 155 264 (accept_3_4 109 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 155 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 108 155
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 155 264
  (Polychromatic418967fa.accept_9_8_2_3_1_447 107 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 155 264 (accept_3_4 106 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 155 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 105 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 155 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 104 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 155 264 (accept_3_4 103 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 155 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 102 155
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 155 264
  (Polychromatic418967fa.accept_7_3_1_5_1_44 101 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 155 264 (accept_3_4 100 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 155 264 (Polychromatic418967fa.accept_10_9_5_4_1_966 99 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 155 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 98 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 155 264 (accept_3_4 97 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 155 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 96 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 155 264
  (Polychromatic418967fa.accept_7_4_1_5_1_540 95 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 155 264 (accept_3_4 94 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 155 264 (Polychromatic418967fa.accept_13_2_12_4_1_943 93 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 155 264 (Polychromatic418967fa.accept_16_12_11_8_1_832 92 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 155 264 (accept_3_4 91 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 155 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 90 155 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 155 264
  (Polychromatic418967fa.accept_9_8_2_3_1_447 89 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 155 264 (accept_3_4 88 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 155 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 87 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 155 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 86 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 155 264 (accept_3_4 85 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 155 264 (Polychromatic418967fa.accept_16_4_11_8_1_1574 84 155 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 155 264
  (Polychromatic418967fa.accept_7_6_1_5_1_322 83 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 155 264 (accept_3_4 82 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 155 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 81 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 155 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 80 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 155 264 (accept_3_4 79 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 155 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 78 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 155 264
  (Polychromatic418967fa.accept_9_5_2_3_1_194 77 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 155 264 (accept_3_4 76 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 155 264 (Polychromatic418967fa.accept_17_7_2_9_1_6396 75 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 155 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 74 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 155 264 (accept_3_4 73 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 155 264 (Polychromatic418967fa.accept_13_7_12_4_1_450 72 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 155 264
  (Polychromatic418967fa.accept_9_8_2_3_1_447 71 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 155 264 (accept_3_4 70 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 155 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 69 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 155 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 68 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 155 264 (accept_3_4 67 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 155 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 66 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 155 264
  (Polychromatic418967fa.accept_19_8_3_17_1_5181 65 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 155 264 (accept_3_4 64 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 155 264 (Polychromatic418967fa.accept_13_11_12_4_1_3945 63 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 155 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 62 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 155 264 (accept_3_4 61 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 155 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 60 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 155 264
  (Polychromatic418967fa.accept_7_3_1_5_1_44 59 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 155 264 (accept_3_4 58 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 155 264 (Polychromatic418967fa.accept_13_5_12_4_1_449 57 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 155 264 (Polychromatic418967fa.accept_10_6_5_4_1_571 56 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 155 264 (accept_3_4 55 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 155 264 (Polychromatic418967fa.accept_13_2_12_4_1_943 54 155
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 155 264
  (Polychromatic418967fa.accept_7_4_1_5_1_540 53 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 155 264 (accept_3_4 52 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 155 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 51 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 155 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 50 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 155 264 (accept_3_4 49 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 155 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 48 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 155 264
  (Polychromatic418967fa.accept_13_8_12_4_1_4858 47 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 155 264 (accept_3_4 46 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 155 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 45 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 155 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 44 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 155 264 (accept_3_4 43 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 155 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 42 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 155 264
  (Polychromatic418967fa.accept_7_6_1_5_1_322 41 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 155 264 (accept_3_4 40 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 155 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 39 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 155 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 38 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 155 264 (accept_3_4 37 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 155 264 (Polychromatic418967fa.accept_10_6_5_4_1_571 36 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 155 264
  (Polychromatic418967fa.accept_9_8_2_3_1_447 35 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 155 264 (accept_3_4 34 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 155 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 33 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 155 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 32 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 155 264 (accept_3_4 31 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 155 264 (Polychromatic418967fa.accept_20_10_15_4_1_7525 30 155 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 155 264
  (Polychromatic418967fa.accept_10_9_5_4_1_966 29 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 155 264 (accept_3_4 28 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 155 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 27 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 155 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 26 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 155 264 (accept_3_4 25 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 155 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 24 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 155 264
  (Polychromatic418967fa.accept_9_5_2_3_1_194 23 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 155 264 (accept_3_4 22 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 155 264 (Polychromatic418967fa.accept_10_1_5_4_1_276 21 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 155 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 20 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 155 264 (accept_3_4 19 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 155 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 18 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 155 264
  (Polychromatic418967fa.accept_7_3_1_5_1_44 17 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 155 264 (accept_3_4 16 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 155 264 (Polychromatic418967fa.accept_9_6_2_3_1_771 15 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 155 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 14 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 155 264 (accept_3_4 13 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 155 264 (Polychromatic418967fa.accept_15_12_5_9_1_3234 12 155 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 155 264
  (Polychromatic418967fa.accept_7_4_1_5_1_540 11 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 155 264 (accept_3_4 10 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  155 264 (Polychromatic418967fa.accept_10_9_5_4_1_966 9 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 155 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 8 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 155 264 (accept_3_4 7 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 155 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 6 155 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 155 264
  (Polychromatic418967fa.accept_9_5_2_3_1_194 5 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 155 264 (accept_3_4 4 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  155 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 3 155 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 155 264 (Polychromatic418967fa.accept_13_2_12_4_1_943 2 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 155 264 (accept_3_4 1 155 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 155
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 111 154 264 (Eq.refl Bool.true) (allA_succ_of_gcd 110 154 264 22 5 7 12 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 154 264
  (Polychromatic418967fa.accept_19_14_2_17_1_678 109 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 108 154 264 2 54 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 107 154 264 (accept_3_5 107 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 154 264 2 53 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 105 154 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 105 154 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 154 264 2 52 77 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 154 264
  (Polychromatic418967fa.accept_9_4_1_3_1_190 103 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 154 264 2 51 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 154 264 (accept_3_5 101 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 154 264 2 50 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 99 154 264 11 9 14 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 98 154 264 2 49 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 154 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 97 154 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 154 264 2 48 77 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 154 264 (accept_3_5 95
  154 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 154 264 2 47 77 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 154 264
  (Polychromatic418967fa.accept_13_2_11_4_1_445 93 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 154 264 2 46 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 154 264 (Polychromatic418967fa.accept_19_15_2_17_1_5163 91 154 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 154 264 2 45 77 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 154 264 (accept_3_5 89 154 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 154 264 22 4 7 12 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 154 264
  (Polychromatic418967fa.accept_9_6_1_3_1_191 87 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 154 264 2 43 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 154 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 85 154 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 154 264 2 42 77 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 154 264 (accept_3_5 83 154 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 154 264 2 41 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 154 264 (Polychromatic418967fa.accept_15_6_4_9_1_1438
  81 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 154 264 2 40 77 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 154 264
  (Polychromatic418967fa.accept_9_7_1_3_1_443 79 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 154 264 2 39 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 77 154 264 11 7 14 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 76 154 264 2 38 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 154 264 (Polychromatic418967fa.accept_13_10_11_4_1_2248 75 154
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 154 264 2 37 77 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 154 264
  (Polychromatic418967fa.accept_13_8_11_4_1_1553 73 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 154 264 2 36 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 154 264 (accept_3_5 71 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 154 264 2 35 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 154 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 69 154 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 154 264 2 34 77 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 154 264
  (Polychromatic418967fa.accept_9_4_1_3_1_190 67 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 154 264 22 3 7 12 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 65 154 264 (accept_3_5 65 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64
  154 264 2 32 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 63 154 264 (Polychromatic418967fa.accept_18_9_10_12_1_5793 63 154 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 154 264 2 31 77 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 154 264
  (Polychromatic418967fa.accept_9_7_1_3_1_443 61 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 154 264 2 30 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 154 264 (accept_3_5 59 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 154 264 2 29 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 154 264 (Polychromatic418967fa.accept_15_12_4_9_1_3204 57 154 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 154 264 2 28 77 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 55 154 264 11 5 14 24 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 54 154 264 2 27 77 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 154 264
  (accept_3_5 53 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 154 264 2 26 77 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 154 264
  (Polychromatic418967fa.accept_9_6_1_3_1_191 51 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 154 264 2 25 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 154 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 49 154 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 154 264 2 24 77 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 154 264 (accept_3_5 47 154 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 154 264 2 23 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 154 264 (Polychromatic418967fa.accept_13_6_11_4_1_938
  45 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 154 264 22 2 7 12
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 154 264
  (Polychromatic418967fa.accept_9_7_1_3_1_443 43 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 154 264 2 21 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 154 264 (accept_3_5 41 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 154 264 2 20 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 154 264 (Polychromatic418967fa.accept_20_19_14_4_1_7634 39 154 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 154 264 2 19 77 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 154 264
  (Polychromatic418967fa.accept_17_3_1_9_1_9012 37 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 154 264 2 18 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 154 264 (accept_3_5 35 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 154 264 2 17 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 33 154 264 11 3 14 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 32 154 264 2 16 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 154 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 31 154 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 154 264 2 15 77 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 154 264 (accept_3_5 29
  154 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 154 264 2 14 77 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 154 264
  (Polychromatic418967fa.accept_15_12_4_9_1_3204 27 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 154 264 2 13 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 154 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 25 154 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 154 264 2 12 77 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 154 264 (accept_3_5 23 154 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 154 264 22 1 7 12 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 154 264 (Polychromatic418967fa.accept_13_8_11_4_1_1553
  21 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 154 264 2 10 77 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 154 264
  (Polychromatic418967fa.accept_13_6_11_4_1_938 19 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 154 264 2 9 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 154 264 (accept_3_5 17 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 154 264 2 8 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 15 154 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 15 154 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 154 264 2 7 77 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 154 264
  (Polychromatic418967fa.accept_9_4_1_3_1_190 13 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 154 264 2 6 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 11 154 264 11 1 14 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 10 154 264 2 5 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 154 264 (Polychromatic418967fa.accept_18_9_10_12_1_5793 9 154
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 154 264 2 4 77 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 154 264
  (Polychromatic418967fa.accept_9_7_1_3_1_443 7 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 154 264 2 3 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 154 264 (accept_3_5 5 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 154
  264 2 2 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3
  154 264 (Polychromatic418967fa.accept_17_3_1_9_1_9012 3 154 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 2 154 264 2 1 77 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 1 154 264 (Polychromatic418967fa.accept_21_1_7_12_1_1465 1 154 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 154
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 112 153 264 (Eq.refl Bool.true) (allA_succ_of_gcd 111 153 264 3 37 51 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 110 153 264
  (Polychromatic418967fa.accept_13_6_10_4_1_957 110 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 153 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 109 153 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 153 264 3 36 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 153 264 (Polychromatic418967fa.accept_10_7_3_4_1_978
  107 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 153 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 106 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 105 153 264 3 35 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 104 153 264 (Polychromatic418967fa.accept_14_6_13_12_1_810 104 153 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 153 264
  (Polychromatic418967fa.accept_15_13_3_9_1_1482 103 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 153 264 3 34 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 153 264 (Polychromatic418967fa.accept_18_11_9_12_1_4427 101 153 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 153 264
  (Polychromatic418967fa.accept_15_10_3_9_1_3285 100 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 99 153 264 3 33 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 98 153 264 (Polychromatic418967fa.accept_13_7_10_4_1_919 98 153 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 153 264
  (Polychromatic418967fa.accept_10_7_3_4_1_978 97 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 153 264 3 32 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 153 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 95 153 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 153 264
  (Polychromatic418967fa.accept_18_4_9_12_1_1175 94 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 93 153 264 3 31 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 92 153 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 92 153 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 153 264
  (Polychromatic418967fa.accept_19_15_1_17_1_670 91 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 153 264 3 30 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 153 264 (Polychromatic418967fa.accept_10_9_3_4_1_985 89 153 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 153 264 (Polychromatic418967fa.accept_7_4_6_5_1_141
  88 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 153 264 3 29 51 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 153 264
  (Polychromatic418967fa.accept_13_8_10_4_1_2270 86 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 153 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 85 153 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 153 264 3 28 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 153 264 (Polychromatic418967fa.accept_13_5_10_4_1_1564
  83 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 153 264
  (Polychromatic418967fa.accept_18_10_9_12_1_3259 82 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 81 153 264 3 27 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 80 153 264 (Polychromatic418967fa.accept_15_5_3_9_1_283 80 153 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 153 264
  (Polychromatic418967fa.accept_10_9_3_4_1_985 79 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 153 264 3 26 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 153 264 (Polychromatic418967fa.accept_10_7_3_4_1_978 77 153 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 153 264
  (Polychromatic418967fa.accept_13_11_10_4_1_1565 76 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 75 153 264 3 25 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 74 153 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 74 153 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 153 264
  (Polychromatic418967fa.accept_13_8_10_4_1_2270 73 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 153 264 3 24 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 153 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 71 153 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 153 264
  (Polychromatic418967fa.accept_13_5_10_4_1_1564 70 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 153 264 3 23 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 153 264 (Polychromatic418967fa.accept_15_8_3_9_1_4220 68 153 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 153 264
  (Polychromatic418967fa.accept_7_4_6_5_1_141 67 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 153 264 3 22 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 153 264 (Polychromatic418967fa.accept_15_5_3_9_1_283 65 153 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 153 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 64
  153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 153 264 3 21 51 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 153 264
  (Polychromatic418967fa.accept_14_6_13_12_1_810 62 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 153 264 (Polychromatic418967fa.accept_19_4_1_17_1_8064 61 153 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 153 264 3 20 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 153 264 (Polychromatic418967fa.accept_10_9_3_4_1_985
  59 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 153 264
  (Polychromatic418967fa.accept_13_6_10_4_1_957 58 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 153 264 3 19 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 153 264 (Polychromatic418967fa.accept_19_18_1_17_1_12076 56 153 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 153 264
  (Polychromatic418967fa.accept_15_10_3_9_1_3285 55 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 153 264 3 18 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 153 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 53 153 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 153 264 (Polychromatic418967fa.accept_16_4_9_8_1_2509
  52 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 153 264 3 17 51 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 153 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 50 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 153 264 (Polychromatic418967fa.accept_10_9_3_4_1_985 49 153 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 153 264 3 16 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 153 264 (Polychromatic418967fa.accept_10_7_3_4_1_978
  47 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 153 264
  (Polychromatic418967fa.accept_7_4_6_5_1_141 46 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 153 264 3 15 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 153 264 (Polychromatic418967fa.accept_13_5_10_4_1_1564 44 153 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 153 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 43 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 153 264 3 14 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 153 264 (Polychromatic418967fa.accept_18_5_9_12_1_8461 41 153 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 153 264
  (Polychromatic418967fa.accept_13_1_10_4_1_954 40 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 153 264 3 13 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 153 264 (Polychromatic418967fa.accept_15_8_3_9_1_4220 38 153 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 153 264
  (Polychromatic418967fa.accept_10_7_3_4_1_978 37 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 153 264 3 12 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 153 264 (Polychromatic418967fa.accept_15_5_3_9_1_283 35 153 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 153 264
  (Polychromatic418967fa.accept_13_8_10_4_1_2270 34 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 153 264 3 11 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 153 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 32 153 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 153 264
  (Polychromatic418967fa.accept_13_5_10_4_1_1564 31 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 153 264 3 10 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 153 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 29 153 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 153 264
  (Polychromatic418967fa.accept_15_13_3_9_1_1482 28 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 153 264 3 9 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 153 264 (Polychromatic418967fa.accept_21_5_6_12_1_7091 26 153 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 153 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 25 153 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 153 264 3 8 51 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 153 264
  (Polychromatic418967fa.accept_15_8_3_9_1_4220 23 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 153 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 22 153 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 153 264 3 7 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 153 264 (Polychromatic418967fa.accept_13_7_10_4_1_919
  20 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 153 264
  (Polychromatic418967fa.accept_10_9_3_4_1_985 19 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 153 264 3 6 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 153 264 (Polychromatic418967fa.accept_10_7_3_4_1_978 17 153 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 153 264 (Polychromatic418967fa.accept_18_16_9_12_1_1182 16 153
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 153 264 3 5 51 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 153 264
  (Polychromatic418967fa.accept_13_1_10_4_1_954 14 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 153 264 (Polychromatic418967fa.accept_15_13_3_9_1_1482 13 153 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 153 264 3 4 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 153 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 11
  153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 153 264
  (Polychromatic418967fa.accept_15_10_3_9_1_3285 10 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 153 264 3 3 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 153 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 8 153 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 153 264 (Polychromatic418967fa.accept_10_7_3_4_1_978 7 153 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 153 264 3 2 51 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 153 264
  (Polychromatic418967fa.accept_13_5_10_4_1_1564 5 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 153 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 4 153 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 153 264 3 1 51 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 153 264 (Polychromatic418967fa.accept_21_2_6_12_1_5506 2 153 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 153 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 1 153 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 153
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 113 152 264 (Eq.refl Bool.true) (allA_succ_of_gcd 112 152 264 8 14 19 33 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 111 152 264
  (Polychromatic418967fa.accept_13_7_9_4_1_918 111 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 110 152 264 2 55 76 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 109 152 264 (accept_3_4 109 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 152 264 4 27 38 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 152 264 (Polychromatic418967fa.accept_10_7_2_4_1_569 107 152 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 152 264 2 53 76 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 152 264
  (Polychromatic418967fa.accept_9_6_8_3_1_183 105 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 152 264 8 13 19 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 152 264 (accept_3_4 103 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 152 264 2 51 76 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 152 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 101 152 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 152 264 4 25 38 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 152 264
  (Polychromatic418967fa.accept_13_8_9_4_1_1552 99 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 152 264 2 49 76 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 152 264 (accept_3_4 97 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 152 264 8 12 19 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 152 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 95 152 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 152 264 2 47 76 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 152 264
  (Polychromatic418967fa.accept_17_8_16_9_1_8952 93 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 152 264 4 23 38 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 152 264 (accept_3_4 91 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 152 264 2 45 76 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 152 264 (Polychromatic418967fa.accept_23_20_14_11_1_16163 89 152 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 152 264 8 11 19 33 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 152 264
  (Polychromatic418967fa.accept_9_6_8_3_1_183 87 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 152 264 2 43 76 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 152 264 (accept_3_4 85 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 152 264 4 21 38 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 152 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 83 152 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 152 264 2 41 76 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 152 264
  (Polychromatic418967fa.accept_17_13_16_9_1_5128 81 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 80 152 264 8 10 19 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 79 152 264 (accept_3_4 79 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 152 264 2 39 76 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 152 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 77 152 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 152 264 4 19 38 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 152 264
  (Polychromatic418967fa.accept_18_3_8_12_1_3283 75 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 152 264 2 37 76 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 152 264 (accept_3_4 73 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 152 264 8 9 19 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 152 264 (Polychromatic418967fa.accept_13_6_9_4_1_2288 71 152 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 152 264 2 35 76 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 152 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 69
  152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 152 264 4 17 38 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 152 264 (accept_3_4 67
  152 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 152 264 2 33 76 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 152 264
  (Polychromatic418967fa.accept_9_2_8_3_1_181 65 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 152 264 8 8 19 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 63 152 264 (Polychromatic418967fa.accept_25_13_2_14_1_16162 63 152 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 152 264 2 31 76 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 152 264 (accept_3_4 61 152 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 152 264 4 15 38 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 152 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 59
  152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 152 264 2 29 76 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 152 264
  (Polychromatic418967fa.accept_10_7_2_4_1_569 57 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 152 264 8 7 19 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 55 152 264 (accept_3_4 55 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54
  152 264 2 27 76 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 152 264 (Polychromatic418967fa.accept_15_8_2_9_1_3200 53 152 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 152 264 4 13 38 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 152 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 51
  152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 152 264 2 25 76 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 152 264 (accept_3_4 49
  152 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 152 264 8 6 19 33 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 152 264
  (Polychromatic418967fa.accept_9_2_8_3_1_181 47 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 152 264 2 23 76 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 152 264 (Polychromatic418967fa.accept_13_6_9_4_1_2288 45 152 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 152 264 4 11 38 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 152 264 (accept_3_4 43 152 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 152 264 2 21 76 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 152 264
  (Polychromatic418967fa.accept_9_5_8_3_1_437 41 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 152 264 8 5 19 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 39 152 264 (Polychromatic418967fa.accept_18_3_8_12_1_3283 39 152 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 152 264 2 19 76 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 152 264 (accept_3_4 37 152 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 36 152 264 4 9 38 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 152 264 (Polychromatic418967fa.accept_21_14_5_12_1_10220 35 152
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 152 264 2 17 76 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 152 264
  (Polychromatic418967fa.accept_9_6_8_3_1_183 33 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 152 264 8 4 19 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 31 152 264 (accept_3_4 31 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30
  152 264 2 15 76 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 152 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 29 152 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 152 264 4 7 38 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 152 264 (Polychromatic418967fa.accept_10_7_2_4_1_569
  27 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 152 264 2 13 76 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 152 264
  (accept_3_4 25 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 152 264 8 3 19 33 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 152 264
  (Polychromatic418967fa.accept_9_5_8_3_1_437 23 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 152 264 2 11 76 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 152 264 (Polychromatic418967fa.accept_13_8_9_4_1_1552 21 152 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 152 264 4 5 38 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 152 264 (accept_3_4 19 152 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 152 264 2 9 76 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 152 264
  (Polychromatic418967fa.accept_10_7_2_4_1_569 17 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 152 264 8 2 19 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 15 152 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 15 152 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 152 264 2 7 76 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 152 264 (accept_3_4 13 152 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 12 152 264 4 3 38 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 152 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 11 152 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 152 264 2 5 76 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 152 264
  (Polychromatic418967fa.accept_21_9_5_12_1_10145 9 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 152 264 8 1 19 33 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 152 264 (accept_3_4 7 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 152
  264 2 3 76 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  152 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 5 152 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 152 264 4 1 38 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 3 152 264 (Polychromatic418967fa.accept_18_3_8_12_1_3283 3 152 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 152 264 2 1 76 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 152 264 (accept_3_4 1 152 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 152
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 114 151 264 (Eq.refl Bool.true) (allA_succ_of_accept 113 151 264 (accept_3_5 113 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 151 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 112 151
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 151 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 111 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 151 264 (accept_3_5 110 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 151 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 109 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 108 151 264 (Polychromatic418967fa.accept_16_12_7_8_1_1589 108 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 151 264 (accept_3_5 107 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 151 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 106 151
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 151 264
  (Polychromatic418967fa.accept_9_6_7_3_1_436 105 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 151 264 (accept_3_5 104 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 151 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 103 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 151 264 (Polychromatic418967fa.accept_13_11_8_4_1_3950 102 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 151 264 (accept_3_5 101 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 151 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 100 151
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 151 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 99 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 151 264 (accept_3_5 98 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 151 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 97 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 151 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 96 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 151 264 (accept_3_5 95 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 151 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 94 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 151 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 93 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 151 264 (accept_3_5 92 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 151 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 91 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 151 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 90 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 151 264 (accept_3_5 89 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 151 264 (Polychromatic418967fa.accept_13_10_8_4_1_3098 88 151 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 151 264
  (Polychromatic418967fa.accept_9_6_7_3_1_436 87 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 151 264 (accept_3_5 86 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 151 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 85 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 151 264 (Polychromatic418967fa.accept_16_4_7_8_1_5753 84 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 151 264 (accept_3_5 83 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 151 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 82 151 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 151 264
  (Polychromatic418967fa.accept_15_6_1_9_1_1476 81 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 151 264 (accept_3_5 80 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 151 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 79 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 151 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 78 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 151 264 (accept_3_5 77 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 151 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 76 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 151 264
  (Polychromatic418967fa.accept_10_5_1_4_1_1444 75 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 151 264 (accept_3_5 74 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 151 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 73 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 151 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 72 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 151 264 (accept_3_5 71 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 151 264 (Polychromatic418967fa.accept_15_10_1_9_1_5356 70 151 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 151 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 69 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 151 264 (accept_3_5 68 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 151 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 67 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 151 264 (Polychromatic418967fa.accept_15_6_1_9_1_1476 66 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 151 264 (accept_3_5 65 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 151 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 64 151 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 151 264
  (Polychromatic418967fa.accept_13_11_8_4_1_3950 63 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 151 264 (accept_3_5 62 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 151 264 (Polychromatic418967fa.accept_13_9_8_4_1_937 61 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 151 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 60 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 151 264 (accept_3_5 59 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 151 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 58 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 151 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 57 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 151 264 (accept_3_5 56 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 151 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 55 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 151 264 (Polychromatic418967fa.accept_19_16_18_17_1_6570 54 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 151 264 (accept_3_5 53 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 151 264 (Polychromatic418967fa.accept_15_7_1_9_1_1500 52 151
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 151 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 51 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 151 264 (accept_3_5 50 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 151 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 49 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 151 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 48 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 151 264 (accept_3_5 47 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 151 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 46 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 151 264
  (Polychromatic418967fa.accept_10_5_1_4_1_1444 45 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 151 264 (accept_3_5 44 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 151 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 43 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 151 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 42 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 151 264 (accept_3_5 41 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 151 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 40 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 151 264
  (Polychromatic418967fa.accept_18_3_7_12_1_1196 39 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 151 264 (accept_3_5 38 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 151 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 37 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 151 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 36 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 151 264 (accept_3_5 35 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 151 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 34 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 151 264
  (Polychromatic418967fa.accept_9_6_7_3_1_436 33 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 151 264 (accept_3_5 32 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 151 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 31 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 151 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 30 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 151 264 (accept_3_5 29 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 151 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 28 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 151 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 27 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 151 264 (accept_3_5 26 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 151 264 (Polychromatic418967fa.accept_10_5_1_4_1_1444 25 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 151 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 24 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 151 264 (accept_3_5 23 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 151 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 22 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 151 264
  (Polychromatic418967fa.accept_15_6_1_9_1_1476 21 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 151 264 (accept_3_5 20 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 151 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 19 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 151 264 (Polychromatic418967fa.accept_17_1_15_9_1_1743 18 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 151 264 (accept_3_5 17 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 151 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 16 151 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 151 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 15 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 151 264 (accept_3_5 14 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 151 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 13 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 151 264 (Polychromatic418967fa.accept_13_12_8_4_1_3099 12 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 151 264 (accept_3_5 11 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 151 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 10 151 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 151 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 9 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 151 264 (accept_3_5 8 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  151 264 (Polychromatic418967fa.accept_10_7_1_4_1_1447 7 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 151 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 6 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 151 264 (accept_3_5 5 151 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 151 264 (Polychromatic418967fa.accept_9_4_7_3_1_43 4 151 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 151 264
  (Polychromatic418967fa.accept_18_3_7_12_1_1196 3 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 151 264 (accept_3_5 2 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  151 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 1 151 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 151
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 115 150 264 (Eq.refl Bool.true) (allA_succ_of_gcd 114 150 264 6 19 25 44 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 150 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 113 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 150 264 2 56 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 111 150 264 3 37 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 110 150 264 2 55 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 150 264 (Polychromatic418967fa.accept_9_1_6_3_1_177 109 150
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 150 264 6 18 25 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 150 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 107 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 150 264 2 53 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 105 150 264 3 35 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 104 150 264 2 52 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 150 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 103 150
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 150 264 6 17 25 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 150 264
  (Polychromatic418967fa.accept_9_2_6_3_1_178 101 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 150 264 2 50 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 99 150 264 3 33 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 98 150 264 2 49 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 150 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 97 150 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 150 264 6 16 25 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 150 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 95 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 150 264 2 47 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 93 150 264 3 31 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 92 150 264 2 46 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 150 264 (Polychromatic418967fa.accept_9_1_6_3_1_177 91 150 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 150 264 6 15 25 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 150 264
  (Polychromatic418967fa.accept_9_8_6_3_1_457 89 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 150 264 2 44 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 87 150 264 3 29 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 86 150 264 2 43 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 150 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 85 150 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 150 264 6 14 25 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 150 264
  (Polychromatic418967fa.accept_9_2_6_3_1_178 83 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 150 264 2 41 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 81 150 264 3 27 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 80 150 264 2 40 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 150 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 79 150 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 150 264 6 13 25 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 150 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 77 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 150 264 2 38 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 75 150 264 3 25 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 74 150 264 2 37 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 150 264 (Polychromatic418967fa.accept_9_1_6_3_1_177 73 150 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 150 264 6 12 25 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 150 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 71 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 150 264 2 35 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 69 150 264 3 23 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 68 150 264 2 34 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 150 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 67 150 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 150 264 6 11 25 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 150 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 65 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 150 264 2 32 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 63 150 264 3 21 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 62 150 264 2 31 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 150 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 61 150 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 150 264 6 10 25 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 150 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 59 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 150 264 2 29 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 57 150 264 3 19 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 56 150 264 2 28 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 150 264 (Polychromatic418967fa.accept_9_1_6_3_1_177 55 150 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 150 264 6 9 25 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 150 264
  (Polychromatic418967fa.accept_9_8_6_3_1_457 53 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 150 264 2 26 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 51 150 264 3 17 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 50 150 264 2 25 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 150 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 49 150 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 150 264 6 8 25 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 150 264
  (Polychromatic418967fa.accept_9_2_6_3_1_178 47 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 150 264 2 23 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 45 150 264 3 15 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 44 150 264 2 22 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 150 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 43 150 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 150 264 6 7 25 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 150 264
  (Polychromatic418967fa.accept_9_5_6_3_1_40 41 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 150 264 2 20 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 39 150 264 3 13 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 38 150 264 2 19 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 150 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 37 150 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 150 264 6 6 25 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 150 264
  (Polychromatic418967fa.accept_9_8_6_3_1_457 35 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 150 264 2 17 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 33 150 264 3 11 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 32 150 264 2 16 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 150 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 31 150 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 150 264 6 5 25 44 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 150 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 29 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 150 264 2 14 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 27 150 264 3 9 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 26 150 264 2 13 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 25 150 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 25 150 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 150 264 6 4 25 44 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 150 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 23 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 150 264 2 11 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 21 150 264 3 7 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 20 150 264 2 10 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 19 150 264 (Polychromatic418967fa.accept_9_1_6_3_1_177 19 150 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 150 264 6 3 25 44 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 150 264
  (Polychromatic418967fa.accept_9_8_6_3_1_457 17 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 150 264 2 8 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 15 150 264 3 5 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 14 150 264 2 7 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 13 150 264 (Polychromatic418967fa.accept_9_4_6_3_1_179 13 150 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 150 264 6 2 25 44 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 150 264
  (Polychromatic418967fa.accept_9_2_6_3_1_178 11 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 150 264 2 5 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 9 150 264 3 3 50 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 8 150 264 2 4 75 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 7 150 264 (Polychromatic418967fa.accept_9_7_6_3_1_456 7 150 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 150 264 6 1 25 44 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 150 264 (Polychromatic418967fa.accept_9_5_6_3_1_40 5
  150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 150 264 2 2 75 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 150 264 3 1 50 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 150 264 2 1 75 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 150 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 1 150 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 150
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 116 149 264 (Eq.refl Bool.true) (allA_succ_of_accept 115 149 264 (accept_3_4 115 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 149 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 114 149
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 149 264
  (Polychromatic418967fa.accept_10_3_9_4_1_960 113 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 149 264 (accept_3_4 112 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 149 264 (Polychromatic418967fa.accept_13_7_6_4_1_933 111 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 149 264 (Polychromatic418967fa.accept_9_2_5_3_1_37 110 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 149 264 (accept_3_4 109 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 149 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 108 149
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 149 264
  (Polychromatic418967fa.accept_9_8_5_3_1_777 107 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 149 264 (accept_3_4 106 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 149 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 105 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 149 264 (Polychromatic418967fa.accept_25_4_24_14_1_16125 104 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 149 264 (accept_3_4 103 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 149 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 102 149
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 149 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 101 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 149 264 (accept_3_4 100 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 149 264 (Polychromatic418967fa.accept_16_3_5_8_1_4543 99 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 149 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 98 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 149 264 (accept_3_4 97 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 149 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 96 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 149 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 95 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 149 264 (accept_3_4 94 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 149 264 (Polychromatic418967fa.accept_10_3_9_4_1_960 93 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 149 264 (Polychromatic418967fa.accept_9_2_5_3_1_37 92 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 149 264 (accept_3_4 91 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 149 264 (Polychromatic418967fa.accept_17_5_13_9_1_9018 90 149 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 149 264
  (Polychromatic418967fa.accept_9_8_5_3_1_777 89 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 149 264 (accept_3_4 88 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 149 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 87 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 149 264 (Polychromatic418967fa.accept_25_11_24_14_1_5295 86 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 149 264 (accept_3_4 85 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 149 264 (Polychromatic418967fa.accept_16_4_5_8_1_2425 84 149
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 149 264
  (Polychromatic418967fa.accept_9_2_5_3_1_37 83 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 149 264 (accept_3_4 82 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 149 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 81 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 149 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 80 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 149 264 (accept_3_4 79 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 149 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 78 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 149 264
  (Polychromatic418967fa.accept_14_7_9_12_1_3975 77 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 149 264 (accept_3_4 76 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 149 264 (Polychromatic418967fa.accept_10_5_9_4_1_1420 75 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 149 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 74 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 149 264 (accept_3_4 73 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 149 264 (Polychromatic418967fa.accept_13_7_6_4_1_933 72 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 149 264
  (Polychromatic418967fa.accept_9_8_5_3_1_777 71 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 149 264 (accept_3_4 70 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 149 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 69 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 149 264 (Polychromatic418967fa.accept_10_8_9_4_1_961 68 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 149 264 (accept_3_4 67 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 149 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 66 149 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 149 264
  (Polychromatic418967fa.accept_9_2_5_3_1_37 65 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 149 264 (accept_3_4 64 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 149 264 (Polychromatic418967fa.accept_10_3_9_4_1_960 63 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 149 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 62 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 149 264 (accept_3_4 61 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 149 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 60 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 149 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 59 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 149 264 (accept_3_4 58 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 149 264 (Polychromatic418967fa.accept_13_5_6_4_1_1582 57 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 149 264 (Polychromatic418967fa.accept_9_2_5_3_1_37 56 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 149 264 (accept_3_4 55 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 149 264 (Polychromatic418967fa.accept_13_2_6_4_1_1593 54 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 149 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 53 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 149 264 (accept_3_4 52 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 149 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 51 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 149 264 (Polychromatic418967fa.accept_13_11_6_4_1_3121 50 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 149 264 (accept_3_4 49 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 149 264 (Polychromatic418967fa.accept_10_8_9_4_1_961 48 149
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 149 264
  (Polychromatic418967fa.accept_9_2_5_3_1_37 47 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 149 264 (accept_3_4 46 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 149 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 45 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 149 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 44 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 149 264 (accept_3_4 43 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 149 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 42 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 149 264
  (Polychromatic418967fa.accept_13_2_6_4_1_1593 41 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 149 264 (accept_3_4 40 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 149 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 39 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 149 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 38 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 149 264 (accept_3_4 37 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 149 264 (Polychromatic418967fa.accept_13_10_6_4_1_1583 36 149 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 149 264
  (Polychromatic418967fa.accept_9_8_5_3_1_777 35 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 149 264 (accept_3_4 34 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 149 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 33 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 149 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 32 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 149 264 (accept_3_4 31 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 149 264 (Polychromatic418967fa.accept_21_9_2_12_1_10144 30 149 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 149 264
  (Polychromatic418967fa.accept_9_2_5_3_1_37 29 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 149 264 (accept_3_4 28 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 149 264 (Polychromatic418967fa.accept_15_12_14_9_1_778 27 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 149 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 26 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 149 264 (accept_3_4 25 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 149 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 24 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 149 264
  (Polychromatic418967fa.accept_10_3_9_4_1_960 23 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 149 264 (accept_3_4 22 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 149 264 (Polychromatic418967fa.accept_14_7_9_12_1_3975 21 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 149 264 (Polychromatic418967fa.accept_9_2_5_3_1_37 20 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 149 264 (accept_3_4 19 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 149 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 18 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 149 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 17 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 149 264 (accept_3_4 16 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 149 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 15 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 149 264 (Polychromatic418967fa.accept_19_14_16_17_1_6565 14 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 149 264 (accept_3_4 13 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 149 264 (Polychromatic418967fa.accept_15_12_14_9_1_778 12 149
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 149 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 11 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 149 264 (accept_3_4 10 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  149 264 (Polychromatic418967fa.accept_13_9_6_4_1_2243 9 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 149 264 (Polychromatic418967fa.accept_9_8_5_3_1_777 8 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 149 264 (accept_3_4 7 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 149 264 (Polychromatic418967fa.accept_9_6_5_3_1_205 6 149 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 149 264
  (Polychromatic418967fa.accept_10_5_9_4_1_1420 5 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 149 264 (accept_3_4 4 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  149 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 3 149 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 149 264 (Polychromatic418967fa.accept_9_2_5_3_1_37 2 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 149 264 (accept_3_4 1 149 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 149
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 117 148 264 (Eq.refl Bool.true) (allA_succ_of_gcd 116 148 264 4 29 37 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 148 264
  (Polychromatic418967fa.accept_7_3_1_5_1_44 115 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 148 264 2 57 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 148 264 (accept_3_5 113 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 148 264 4 28 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 148 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 111 148 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 148 264 2 55 74 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 148 264
  (Polychromatic418967fa.accept_7_4_1_5_1_540 109 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 148 264 4 27 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 148 264 (accept_3_5 107 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 148 264 2 53 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 105 148 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 105 148 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 148 264 4 26 37 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 148 264
  (Polychromatic418967fa.accept_13_12_5_4_1_3133 103 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 148 264 2 51 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 148 264 (accept_3_5 101 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 148 264 4 25 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 148 264 (Polychromatic418967fa.accept_10_9_8_4_1_970 99 148 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 148 264 2 49 74 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 148 264
  (Polychromatic418967fa.accept_7_6_1_5_1_322 97 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 148 264 4 24 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 148 264 (accept_3_5 95 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 148 264 2 47 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 148 264 (Polychromatic418967fa.accept_13_2_5_4_1_3926 93 148 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 148 264 4 23 37 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 148 264
  (Polychromatic418967fa.accept_9_1_4_3_1_201 91 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 148 264 2 45 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 148 264 (accept_3_5 89 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 148 264 4 22 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 148 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 87 148 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 148 264 2 43 74 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 148 264
  (Polychromatic418967fa.accept_16_5_4_8_1_1560 85 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 148 264 4 21 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 148 264 (accept_3_5 83 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 148 264 2 41 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 148 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 81 148 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 148 264 4 20 37 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 148 264
  (Polychromatic418967fa.accept_9_7_4_3_1_204 79 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 148 264 2 39 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 148 264 (accept_3_5 77 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 148 264 4 19 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 148 264 (Polychromatic418967fa.accept_13_10_5_4_1_3107 75 148 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 148 264 2 37 74 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 148 264
  (Polychromatic418967fa.accept_7_3_1_5_1_44 73 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 148 264 4 18 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 148 264 (accept_3_5 71 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 148 264 2 35 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 148 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 69 148 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 148 264 4 17 37 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 148 264
  (Polychromatic418967fa.accept_7_4_1_5_1_540 67 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 148 264 2 33 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 148 264 (accept_3_5 65 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 148 264 4 16 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 148 264 (Polychromatic418967fa.accept_15_3_13_9_1_3196 63 148 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 148 264 2 31 74 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 148 264
  (Polychromatic418967fa.accept_9_7_4_3_1_204 61 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 148 264 4 15 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 148 264 (accept_3_5 59 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 148 264 2 29 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 148 264 (Polychromatic418967fa.accept_16_9_4_8_1_2533 57 148 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 148 264 4 14 37 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 148 264
  (Polychromatic418967fa.accept_7_6_1_5_1_322 55 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 148 264 2 27 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 148 264 (accept_3_5 53 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 148 264 4 13 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 148 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 51 148 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 148 264 2 25 74 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 148 264
  (Polychromatic418967fa.accept_10_9_8_4_1_970 49 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 148 264 4 12 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 148 264 (accept_3_5 47 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 148 264 2 23 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 148 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 45 148 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 148 264 4 11 37 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 148 264
  (Polychromatic418967fa.accept_9_7_4_3_1_204 43 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 148 264 2 21 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 148 264 (accept_3_5 41 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 148 264 4 10 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 148 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 39 148 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 148 264 2 19 74 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 148 264
  (Polychromatic418967fa.accept_9_1_4_3_1_201 37 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 148 264 4 9 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 148 264 (accept_3_5 35 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34
  148 264 2 17 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 33 148 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 33 148 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 148 264 4 8 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 148 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 31
  148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 148 264 2 15 74 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 148 264 (accept_3_5 29
  148 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 148 264 4 7 37 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 148 264
  (Polychromatic418967fa.accept_7_6_1_5_1_322 27 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 148 264 2 13 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 148 264 (Polychromatic418967fa.accept_7_4_1_5_1_540 25 148 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 148 264 4 6 37 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 148 264 (accept_3_5 23 148 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 148 264 2 11 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 148 264 (Polychromatic418967fa.accept_16_5_4_8_1_1560
  21 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 148 264 4 5 37 66
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 148 264
  (Polychromatic418967fa.accept_9_1_4_3_1_201 19 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 148 264 2 9 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 148 264 (accept_3_5 17 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 148 264 4 4 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 15 148 264 (Polychromatic418967fa.accept_9_6_4_3_1_203 15 148 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 148 264 2 7 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 148 264 (Polychromatic418967fa.accept_7_6_1_5_1_322 13
  148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 148 264 4 3 37 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 148 264 (accept_3_5 11
  148 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 148 264 2 5 74 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 148 264
  (Polychromatic418967fa.accept_10_9_8_4_1_970 9 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 148 264 4 2 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 148 264 (Polychromatic418967fa.accept_9_7_4_3_1_204 7 148 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 148 264 2 3 74 132 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 148 264 (accept_3_5 5 148 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 4 148 264 4 1 37 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 148 264 (Polychromatic418967fa.accept_7_3_1_5_1_44 3 148 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 148 264 2 1 74 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 148 264
  (Polychromatic418967fa.accept_9_1_4_3_1_201 1 148 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 148
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 118 147 264 (Eq.refl Bool.true) (allA_succ_of_gcd 117 147 264 3 39 49 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 116 147 264
  (Polychromatic418967fa.accept_16_4_3_8_1_2486 116 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 147 264 (Polychromatic418967fa.accept_15_10_12_9_1_776 115 147 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 114 147 264 3 38 49 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 147 264
  (Polychromatic418967fa.accept_10_3_7_4_1_584 113 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 147 264 (Polychromatic418967fa.accept_10_2_7_4_1_967 112 147 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 111 147 264 3 37 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 110 147 264
  (Polychromatic418967fa.accept_15_5_12_9_1_2253 110 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 147 264 (Polychromatic418967fa.accept_15_4_12_9_1_773 109 147 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 147 264 3 36 49 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 147 264
  (Polychromatic418967fa.accept_14_9_7_12_1_4034 107 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 106 147 264 (Polychromatic418967fa.accept_19_11_14_17_1_6607 106 147 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 105 147 264 3 35 49 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 104 147 264
  (Polychromatic418967fa.accept_15_14_12_9_1_3216 104 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 147 264 (Polychromatic418967fa.accept_10_3_7_4_1_584 103 147 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 147 264 3 34 49 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 147 264
  (Polychromatic418967fa.accept_10_1_7_4_1_968 101 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 147 264 (Polychromatic418967fa.accept_14_2_7_12_1_1485 100 147 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 99 147 264 3 33 49 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 147 264
  (Polychromatic418967fa.accept_18_8_3_12_1_3247 98 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 147 264 (Polychromatic418967fa.accept_18_7_3_12_1_3241 97 147 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 147 264 3 32 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 147 264 (Polychromatic418967fa.accept_15_5_12_9_1_2253
  95 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 147 264
  (Polychromatic418967fa.accept_15_4_12_9_1_773 94 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 93 147 264 3 31 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 92 147 264 (Polychromatic418967fa.accept_10_2_7_4_1_967 92 147 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 147 264 (Polychromatic418967fa.accept_10_1_7_4_1_968
  91 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 147 264 3 30 49 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 147 264
  (Polychromatic418967fa.accept_14_5_7_12_1_4006 89 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 147 264 (Polychromatic418967fa.accept_17_3_11_9_1_5100 88 147 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 147 264 3 29 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 147 264 (Polychromatic418967fa.accept_14_2_7_12_1_1485
  86 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 147 264
  (Polychromatic418967fa.accept_15_10_12_9_1_776 85 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 147 264 3 28 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 147 264 (Polychromatic418967fa.accept_10_3_7_4_1_584 83 147 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 147 264 (Polychromatic418967fa.accept_10_2_7_4_1_967
  82 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 147 264 3 27 49 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 147 264
  (Polychromatic418967fa.accept_15_5_12_9_1_2253 80 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 147 264 (Polychromatic418967fa.accept_14_9_7_12_1_4034 79 147 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 147 264 3 26 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 147 264 (Polychromatic418967fa.accept_16_13_3_8_1_2422
  77 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 147 264
  (Polychromatic418967fa.accept_16_12_3_8_1_5729 76 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 147 264 3 25 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 147 264 (Polychromatic418967fa.accept_15_14_12_9_1_3216 74 147 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 147 264
  (Polychromatic418967fa.accept_10_3_7_4_1_584 73 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 147 264 3 24 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 147 264 (Polychromatic418967fa.accept_10_1_7_4_1_968 71 147 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 147 264
  (Polychromatic418967fa.accept_15_10_12_9_1_776 70 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 147 264 3 23 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 147 264 (Polychromatic418967fa.accept_16_4_3_8_1_2486 68 147 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 147 264
  (Polychromatic418967fa.accept_18_13_3_12_1_3207 67 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 66 147 264 3 22 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 65 147 264 (Polychromatic418967fa.accept_14_9_7_12_1_4034 65 147 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 147 264
  (Polychromatic418967fa.accept_15_4_12_9_1_773 64 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 147 264 3 21 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 147 264 (Polychromatic418967fa.accept_10_2_7_4_1_967 62 147 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 147 264 (Polychromatic418967fa.accept_10_1_7_4_1_968
  61 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 147 264 3 20 49 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 147 264
  (Polychromatic418967fa.accept_15_14_12_9_1_3216 59 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 147 264 (Polychromatic418967fa.accept_14_2_7_12_1_1485 58 147 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 147 264 3 19 49 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 147 264
  (Polychromatic418967fa.accept_18_2_3_12_1_1155 56 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 147 264 (Polychromatic418967fa.accept_15_10_12_9_1_776 55 147 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 147 264 3 18 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 147 264 (Polychromatic418967fa.accept_10_3_7_4_1_584
  53 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 147 264
  (Polychromatic418967fa.accept_10_2_7_4_1_967 52 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 147 264 3 17 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 147 264 (Polychromatic418967fa.accept_15_5_12_9_1_2253 50 147 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 147 264
  (Polychromatic418967fa.accept_15_4_12_9_1_773 49 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 147 264 3 16 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 147 264 (Polychromatic418967fa.accept_14_5_7_12_1_4006 47 147 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 147 264
  (Polychromatic418967fa.accept_26_20_17_4_1_16161 46 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 45 147 264 3 15 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 44 147 264 (Polychromatic418967fa.accept_14_2_7_12_1_1485 44 147 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 147 264
  (Polychromatic418967fa.accept_10_3_7_4_1_584 43 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 147 264 3 14 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 147 264 (Polychromatic418967fa.accept_10_1_7_4_1_968 41 147 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 147 264
  (Polychromatic418967fa.accept_15_10_12_9_1_776 40 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 147 264 3 13 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 147 264 (Polychromatic418967fa.accept_18_2_3_12_1_1155 38 147 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 147 264
  (Polychromatic418967fa.accept_14_9_7_12_1_4034 37 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 147 264 3 12 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 147 264 (Polychromatic418967fa.accept_15_5_12_9_1_2253 35 147 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 147 264
  (Polychromatic418967fa.accept_15_4_12_9_1_773 34 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 147 264 3 11 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 147 264 (Polychromatic418967fa.accept_10_2_7_4_1_967 32 147 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 147 264 (Polychromatic418967fa.accept_10_1_7_4_1_968
  31 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 147 264 3 10 49 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 147 264
  (Polychromatic418967fa.accept_15_14_12_9_1_3216 29 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 147 264 (Polychromatic418967fa.accept_16_12_3_8_1_5729 28 147 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 27 147 264 3 9 49 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 26 147 264
  (Polychromatic418967fa.accept_18_8_3_12_1_3247 26 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 147 264 (Polychromatic418967fa.accept_15_10_12_9_1_776 25 147 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 147 264 3 8 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 147 264 (Polychromatic418967fa.accept_10_3_7_4_1_584
  23 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 147 264
  (Polychromatic418967fa.accept_10_2_7_4_1_967 22 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 21 147 264 3 7 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 20 147 264 (Polychromatic418967fa.accept_15_5_12_9_1_2253 20 147 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 147 264 (Polychromatic418967fa.accept_14_5_7_12_1_4006 19 147
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 147 264 3 6 49 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 147 264
  (Polychromatic418967fa.accept_20_17_7_4_1_7671 17 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 147 264 (Polychromatic418967fa.accept_14_2_7_12_1_1485 16 147 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 147 264 3 5 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 147 264
  (Polychromatic418967fa.accept_15_14_12_9_1_3216 14 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 147 264 (Polychromatic418967fa.accept_10_3_7_4_1_584 13 147 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 147 264 3 4 49 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 147 264
  (Polychromatic418967fa.accept_10_1_7_4_1_968 11 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 147 264 (Polychromatic418967fa.accept_15_10_12_9_1_776 10 147 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 147 264 3 3 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 147 264 (Polychromatic418967fa.accept_17_8_11_9_1_5099 8 147 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 147 264
  (Polychromatic418967fa.accept_18_7_3_12_1_3241 7 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 147 264 3 2 49 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 147 264 (Polychromatic418967fa.accept_14_5_7_12_1_4006 5 147 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 147 264 (Polychromatic418967fa.accept_15_4_12_9_1_773 4 147 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 147 264 3 1 49 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 147 264
  (Polychromatic418967fa.accept_10_2_7_4_1_967 2 147 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 147 264 (Polychromatic418967fa.accept_10_1_7_4_1_968 1 147 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 147
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 119 146 264 (Eq.refl Bool.true) (allA_succ_of_gcd 118 146 264 2 59 73 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 117 146 264
  (Polychromatic418967fa.accept_25_17_21_14_1_16160 117 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 116 146 264 2 58 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 115 146 264 (accept_3_4 115 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 146 264 2 57 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 146 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 113 146 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 146 264 2 56 73 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 111 146 264
  (Polychromatic418967fa.accept_13_7_3_4_1_459 111 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 110 146 264 2 55 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 109 146 264 (accept_3_4 109 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 146 264 2 54 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 146 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 107 146 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 146 264 2 53 73 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 146 264
  (Polychromatic418967fa.accept_9_6_2_3_1_771 105 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 146 264 2 52 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 146 264 (accept_3_4 103 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 146 264 2 51 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 146 264 (Polychromatic418967fa.accept_17_16_10_9_1_11361 101 146 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 146 264 2 50 73 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 146 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 99 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 146 264 2 49 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 146 264 (accept_3_4 97 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 146 264 2 48 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 146 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 95 146 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 146 264 2 47 73 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 146 264
  (Polychromatic418967fa.accept_18_3_2_12_1_5751 93 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 146 264 2 46 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 146 264 (accept_3_4 91 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 146 264 2 45 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 146 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 89 146 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 146 264 2 44 73 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 146 264
  (Polychromatic418967fa.accept_9_6_2_3_1_771 87 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 146 264 2 43 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 146 264 (accept_3_4 85 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 146 264 2 42 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 146 264 (Polychromatic418967fa.accept_14_13_6_12_1_3126 83 146 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 146 264 2 41 73 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 146 264
  (Polychromatic418967fa.accept_7_4_6_5_1_141 81 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 146 264 2 40 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 146 264 (accept_3_4 79 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 146 264 2 39 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 146 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 77 146 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 146 264 2 38 73 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 146 264
  (Polychromatic418967fa.accept_10_5_6_4_1_64 75 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 146 264 2 37 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 146 264 (accept_3_4 73 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 146 264 2 36 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 146 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 71 146 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 146 264 2 35 73 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 146 264
  (Polychromatic418967fa.accept_9_6_2_3_1_771 69 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 146 264 2 34 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 146 264 (accept_3_4 67 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 146 264 2 33 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 146 264 (Polychromatic418967fa.accept_10_5_6_4_1_64 65 146 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 146 264 2 32 73 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 146 264
  (Polychromatic418967fa.accept_19_6_13_17_1_8015 63 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 62 146 264 2 31 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 61 146 264 (accept_3_4 61 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 146 264 2 30 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 146 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 59 146 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 146 264 2 29 73 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 146 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 57 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 146 264 2 28 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 146 264 (accept_3_4 55 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 146 264 2 27 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 146 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 53 146 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 146 264 2 26 73 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 146 264
  (Polychromatic418967fa.accept_9_6_2_3_1_771 51 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 146 264 2 25 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 146 264 (accept_3_4 49 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 146 264 2 24 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 146 264 (Polychromatic418967fa.accept_15_2_11_9_1_263 47 146 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 146 264 2 23 73 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 146 264
  (Polychromatic418967fa.accept_10_5_6_4_1_64 45 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 146 264 2 22 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 146 264 (accept_3_4 43 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 146 264 2 21 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 146 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 41 146 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 146 264 2 20 73 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 146 264
  (Polychromatic418967fa.accept_7_4_6_5_1_141 39 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 146 264 2 19 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 146 264 (accept_3_4 37 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 146 264 2 18 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 146 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 35 146 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 146 264 2 17 73 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 146 264
  (Polychromatic418967fa.accept_9_6_2_3_1_771 33 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 146 264 2 16 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 146 264 (accept_3_4 31 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 146 264 2 15 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 146 264 (Polychromatic418967fa.accept_7_1_6_5_1_39 29 146 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 146 264 2 14 73 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 146 264
  (Polychromatic418967fa.accept_13_1_3_4_1_925 27 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 146 264 2 13 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 146 264 (accept_3_4 25 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 146 264 2 12 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 146 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 23 146 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 146 264 2 11 73 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 146 264
  (Polychromatic418967fa.accept_15_6_11_9_1_3215 21 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 146 264 2 10 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 146 264 (accept_3_4 19 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 146 264 2 9 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 146 264 (Polychromatic418967fa.accept_9_8_2_3_1_447 17 146 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 146 264 2 8 73 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 146 264
  (Polychromatic418967fa.accept_7_1_6_5_1_39 15 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 146 264 2 7 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 146 264 (accept_3_4 13 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 146 264 2 6 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 146 264 (Polychromatic418967fa.accept_7_4_6_5_1_141 11 146 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 146 264 2 5 73 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 146 264
  (Polychromatic418967fa.accept_19_9_13_17_1_9506 9 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 146 264 2 4 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 146 264 (accept_3_4 7 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 146
  264 2 3 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  146 264 (Polychromatic418967fa.accept_9_5_2_3_1_194 5 146 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 146 264 2 2 73 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 146 264 (Polychromatic418967fa.accept_17_3_10_9_1_8970 3 146 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 146 264 2 1 73 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 146 264 (accept_3_4 1 146 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 146
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 120 145 264 (Eq.refl Bool.true) (allA_succ_of_accept 119 145 264 (accept_3_5 119 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 145 264 (Polychromatic418967fa.accept_25_18_20_14_1_10983 118
  145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 145 264
  (Polychromatic418967fa.accept_15_12_10_9_1_798 117 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 145 264 (accept_3_5 116 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 145 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 115 145 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 145 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 114 145
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 145 264 (accept_3_5 113 145
  264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 145 264
  (Polychromatic418967fa.accept_9_4_1_3_1_190 112 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 111 145 264 (Polychromatic418967fa.accept_10_1_5_4_1_276 111 145 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 145 264 (accept_3_5 110 145 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 145 264 (Polychromatic418967fa.accept_10_9_5_4_1_966 109 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 145 264
  (Polychromatic418967fa.accept_14_10_5_12_1_3995 108 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 145 264 (accept_3_5 107 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 145 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 106 145 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 145 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 105 145
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 145 264 (accept_3_5 104 145
  264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 145 264
  (Polychromatic418967fa.accept_9_4_1_3_1_190 103 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 102 145 264 (Polychromatic418967fa.accept_13_11_2_4_1_1590 102 145 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 145 264 (accept_3_5 101 145 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 100 145 264 (Polychromatic418967fa.accept_16_4_1_8_1_835 100 145 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 145 264
  (Polychromatic418967fa.accept_10_9_5_4_1_966 99 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 145 264 (accept_3_5 98 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 145 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 97 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 145 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 96 145 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 145 264 (accept_3_5 95 145 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 145 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 94 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 145 264
  (Polychromatic418967fa.accept_15_3_10_9_1_769 93 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 145 264 (accept_3_5 92 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 145 264 (Polychromatic418967fa.accept_10_1_5_4_1_276 91 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 145 264 (Polychromatic418967fa.accept_13_12_2_4_1_3131 90 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 145 264 (accept_3_5 89 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 145 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 88 145 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 145 264
  (Polychromatic418967fa.accept_9_6_1_3_1_191 87 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 145 264 (accept_3_5 86 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 145 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 85 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 145 264 (Polychromatic418967fa.accept_13_6_2_4_1_923 84 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 145 264 (accept_3_5 83 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 145 264 (Polychromatic418967fa.accept_19_6_12_17_1_12050 82
  145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 145 264
  (Polychromatic418967fa.accept_10_1_5_4_1_276 81 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 145 264 (accept_3_5 80 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 145 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 79 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 145 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 78 145 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 145 264 (accept_3_5 77 145 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 145 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 76 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 145 264
  (Polychromatic418967fa.accept_18_3_1_12_1_4419 75 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 145 264 (accept_3_5 74 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 145 264 (Polychromatic418967fa.accept_14_3_5_12_1_4000 73 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 145 264 (Polychromatic418967fa.accept_15_12_10_9_1_798 72 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 145 264 (accept_3_5 71 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 145 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 70 145 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 145 264
  (Polychromatic418967fa.accept_9_6_1_3_1_191 69 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 145 264 (accept_3_5 68 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 145 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 67 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 145 264 (Polychromatic418967fa.accept_10_6_5_4_1_571 66 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 145 264 (accept_3_5 65 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 145 264 (Polychromatic418967fa.accept_13_12_2_4_1_3131 64 145
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 145 264
  (Polychromatic418967fa.accept_13_11_2_4_1_1590 63 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 145 264 (accept_3_5 62 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 145 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 61 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 145 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 60 145 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 145 264 (accept_3_5 59 145 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 145 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 58 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 145 264
  (Polychromatic418967fa.accept_13_5_2_4_1_3955 57 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 145 264 (accept_3_5 56 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 145 264 (Polychromatic418967fa.accept_16_7_1_8_1_5796 55 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 145 264 (Polychromatic418967fa.accept_26_2_15_4_1_16159 54 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 145 264 (accept_3_5 53 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 145 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 52 145 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 145 264
  (Polychromatic418967fa.accept_9_6_1_3_1_191 51 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 145 264 (accept_3_5 50 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 145 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 49 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 145 264 (Polychromatic418967fa.accept_15_3_10_9_1_769 48 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 145 264 (accept_3_5 47 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 145 264 (Polychromatic418967fa.accept_10_6_5_4_1_571 46 145
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 145 264
  (Polychromatic418967fa.accept_13_6_2_4_1_923 45 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 145 264 (accept_3_5 44 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 145 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 43 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 145 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 42 145 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 145 264 (accept_3_5 41 145 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 145 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 40 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 145 264
  (Polychromatic418967fa.accept_10_9_5_4_1_966 39 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 145 264 (accept_3_5 38 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 145 264 (Polychromatic418967fa.accept_13_11_2_4_1_1590 37 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 145 264 (Polychromatic418967fa.accept_10_6_5_4_1_571 36 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 145 264 (accept_3_5 35 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 145 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 34 145 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 145 264
  (Polychromatic418967fa.accept_9_6_1_3_1_191 33 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 145 264 (accept_3_5 32 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 145 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 31 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 145 264 (Polychromatic418967fa.accept_20_10_5_4_1_7511 30 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 145 264 (accept_3_5 29 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 145 264 (Polychromatic418967fa.accept_16_12_1_8_1_5767 28 145
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 145 264
  (Polychromatic418967fa.accept_15_12_10_9_1_798 27 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 145 264 (accept_3_5 26 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 145 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 25 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 145 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 24 145 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 145 264 (accept_3_5 23 145 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 145 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 22 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 145 264
  (Polychromatic418967fa.accept_10_1_5_4_1_276 21 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 145 264 (accept_3_5 20 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 145 264 (Polychromatic418967fa.accept_10_9_5_4_1_966 19 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 145 264 (Polychromatic418967fa.accept_13_5_2_4_1_3955 18 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 145 264 (accept_3_5 17 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 145 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 16 145 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 145 264
  (Polychromatic418967fa.accept_9_6_1_3_1_191 15 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 145 264 (accept_3_5 14 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 145 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 13 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 145 264 (Polychromatic418967fa.accept_13_12_2_4_1_3131 12 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 145 264 (accept_3_5 11 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 145 264 (Polychromatic418967fa.accept_14_10_5_12_1_3995 10 145
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 145 264
  (Polychromatic418967fa.accept_10_9_5_4_1_966 9 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 145 264 (accept_3_5 8 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  145 264 (Polychromatic418967fa.accept_9_7_1_3_1_443 7 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 145 264 (Polychromatic418967fa.accept_9_6_1_3_1_191 6 145 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 145 264 (accept_3_5 5 145 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 145 264 (Polychromatic418967fa.accept_9_4_1_3_1_190 4 145 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 145 264
  (Polychromatic418967fa.accept_14_3_5_12_1_4000 3 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 145 264 (accept_3_5 2 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  145 264 (Polychromatic418967fa.accept_10_1_5_4_1_276 1 145 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 145
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 121 144 264 (Eq.refl Bool.true) (allA_succ_of_gcd 120 144 264 24 5 6 11 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 119 144 264
  (Polychromatic418967fa.accept_19_5_11_17_1_6536 119 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 118 144 264 2 59 72 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 117 144 264 3 39 48 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 116 144 264 4 29 36 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 144 264
  (Polychromatic418967fa.accept_27_7_9_21_1_12435 115 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 114 144 264 6 19 24 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 113 144 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 113 144 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 144 264 8 14 18 33 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 111 144 264 3 37 48 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 110 144 264 2 55 72 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 144 264
  (Polychromatic418967fa.accept_13_5_1_4_1_3966 109 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 144 264 12 9 12 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 144 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 107 144 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 144 264 2 53 72 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 105 144 264 3 35 48 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 104 144 264 8 13 18 33
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 144 264
  (Polychromatic418967fa.accept_17_1_8_9_1_1810 103 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 144 264 6 17 24 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 144 264 (Polychromatic418967fa.accept_13_10_1_4_1_3103 101 144 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 144 264 4 25 36 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 99 144 264 3 33 48 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 98 144 264 2 49 72 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 144 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 97 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 144 264 24 4 6 11 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 95 144 264 (Polychromatic418967fa.accept_21_11_18_12_1_1494 95 144 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 144 264 2 47 72 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 93 144 264 3 31 48 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 92 144 264 4 23 36 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 144 264
  (Polychromatic418967fa.accept_17_6_8_9_1_1771 91 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 144 264 6 15 24 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 144 264 (Polychromatic418967fa.accept_19_13_11_17_1_5152 89 144 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 144 264 8 11 18 33 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 144 264 3 29 48 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 144 264 2 43 72 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 144 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 85 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 144 264 12 7 12 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 144 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 83 144 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 144 264 2 41 72 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 144 264 3 27 48 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 144 264 8 10 18 33 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 144 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 79 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 144 264 6 13 24 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 144 264 (Polychromatic418967fa.accept_21_14_18_12_1_10349 77 144 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 144 264 4 19 36 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 144 264 3 25 48 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 144 264 2 37 72 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 144 264
  (Polychromatic418967fa.accept_32_9_16_8_1_16158 73 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 72 144 264 24 3 6 11 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 71 144 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 71 144 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 144 264 2 35 72 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 144 264 3 23 48 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 144 264 4 17 36 66
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 144 264
  (Polychromatic418967fa.accept_17_16_8_9_1_1772 67 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 144 264 6 11 24 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 144 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 65 144 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 144 264 8 8 18 33 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 144 264 3 21 48 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 144 264 2 31 72 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 144 264
  (Polychromatic418967fa.accept_19_4_11_17_1_9505 61 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 60 144 264 12 5 12 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 59 144 264 (Polychromatic418967fa.accept_27_5_9_21_1_16157 59 144 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 144 264 2 29 72 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 144 264 3 19 48 88
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 144 264 8 7 18 33
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 144 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 55 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 144 264 6 9 24 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 144 264 (Polychromatic418967fa.accept_21_11_18_12_1_1494 53 144 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 144 264 4 13 36 66 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 144 264 3 17 48 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 144 264 2 25 72 132 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 144 264
  (Polychromatic418967fa.accept_13_10_1_4_1_3103 49 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 144 264 24 2 6 11 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 144 264 (Polychromatic418967fa.accept_19_9_11_17_1_9445 47 144 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 144 264 2 23 72 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 144 264 3 15 48 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 144 264 4 11 36 66 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 144 264
  (Polychromatic418967fa.accept_7_1_4_5_1_35 43 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 144 264 6 7 24 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 144 264 (Polychromatic418967fa.accept_7_6_4_5_1_314 41 144 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 144 264 8 5 18 33 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 144 264 3 13 48 88 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 144 264 2 19 72 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 144 264
  (Polychromatic418967fa.accept_7_2_4_5_1_313 37 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 144 264 12 3 12 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 144 264 (Polychromatic418967fa.accept_17_1_8_9_1_1810 35 144 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 144 264 2 17 72 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 144 264 3 11 48 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 144 264 8 4 18 33 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 144 264
  (Polychromatic418967fa.accept_13_5_1_4_1_3966 31 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 144 264 6 5 24 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 144 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 29 144 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 144 264 4 7 36 66 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 144 264 3 9 48 88 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 144 264 2 13 72 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 144 264
  (Polychromatic418967fa.accept_19_6_11_17_1_2611 25 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 24 144 264 24 1 6 11 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 23 144 264 (Polychromatic418967fa.accept_7_2_4_5_1_313 23 144 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 144 264 2 11 72 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 144 264 3 7 48 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 144 264 4 5 36 66 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 144 264
  (Polychromatic418967fa.accept_21_19_18_12_1_10350 19 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 18 144 264 6 3 24 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 17 144 264 (Polychromatic418967fa.accept_23_17_6_11_1_16156 17 144 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 144 264 8 2 18 33 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 144 264 3 5 48 88 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 144 264 2 7 72 132
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 144 264
  (Polychromatic418967fa.accept_7_6_4_5_1_314 13 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 144 264 12 1 12 22 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 144 264 (Polychromatic418967fa.accept_17_11_8_9_1_8919 11 144 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 144 264 2 5 72 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 144 264 3 3 48 88 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 144 264 8 1 18 33 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 144 264
  (Polychromatic418967fa.accept_21_7_18_12_1_1493 7 144 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 144 264 6 1 24 44 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 144 264 (Polychromatic418967fa.accept_13_5_1_4_1_3966 5 144 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 144 264 4 1 36 66 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 144 264 3 1 48 88 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 144 264 2 1 72 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 144 264 (Polychromatic418967fa.accept_7_1_4_5_1_35 1 144 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 144
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 122 143 264 (Eq.refl Bool.true) (allA_succ_of_gcd 121 143 264 11 11 13 24 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 120 143 264
  (Polychromatic418967fa.accept_7_1_3_5_1_33 120 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 119 143 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 119 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 143 264 (accept_3_4 118 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 117 143 264 (Polychromatic418967fa.accept_10_7_3_4_1_978 117 143 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 143 264
  (Polychromatic418967fa.accept_16_4_15_8_1_2413 116 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 115 143 264 (accept_3_4 115 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 114 143 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 114 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 143 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 113 143
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 143 264 (accept_3_4 112 143
  264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 143 264
  (Polychromatic418967fa.accept_21_6_17_12_1_10348 111 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 110 143 264 11 10 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 109 143 264 (accept_3_4 109 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 108 143 264 (Polychromatic418967fa.accept_15_3_8_9_1_795 108 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 143 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 107 143
  264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 143 264 (accept_3_4 106 143
  264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 143 264
  (Polychromatic418967fa.accept_9_6_8_3_1_183 105 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 143 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 104 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 143 264 (accept_3_4 103 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 143 264 (Polychromatic418967fa.accept_19_7_10_17_1_8088 102 143 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 143 264
  (Polychromatic418967fa.accept_9_2_8_3_1_181 101 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 143 264 (accept_3_4 100 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 99
  143 264 11 9 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 98 143 264 (Polychromatic418967fa.accept_23_6_5_11_1_16155 98 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 143 264 (accept_3_4 97 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 143 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 96 143 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 143 264
  (Polychromatic418967fa.accept_9_5_8_3_1_437 95 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 143 264 (accept_3_4 94 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 143 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 93 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 143 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 92 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 143 264 (accept_3_4 91 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 143 264 (Polychromatic418967fa.accept_17_5_7_9_1_5122 90 143 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 143 264
  (Polychromatic418967fa.accept_10_9_3_4_1_985 89 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 143 264 11 8 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 143 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 87 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 143 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 86
  143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 143 264 (accept_3_4 85
  143 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 143 264
  (Polychromatic418967fa.accept_16_4_15_8_1_2413 84 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 143 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 83 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 143 264 (accept_3_4 82 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 143 264 (Polychromatic418967fa.accept_16_1_15_8_1_2411 81 143 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 143 264
  (Polychromatic418967fa.accept_19_4_10_17_1_5194 80 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 143 264 (accept_3_4 79 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 143 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 78 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 77 143 264 11 7 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 76 143 264 (accept_3_4 76 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 143 264 (Polychromatic418967fa.accept_14_5_3_12_1_324 75 143 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 143 264
  (Polychromatic418967fa.accept_9_2_8_3_1_181 74 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 143 264 (accept_3_4 73 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 143 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 72 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 143 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 71 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 143 264 (accept_3_4 70 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 143 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 69 143 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 143 264
  (Polychromatic418967fa.accept_9_5_8_3_1_437 68 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 143 264 (accept_3_4 67 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66
  143 264 11 6 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 65 143 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 65 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 143 264 (accept_3_4 64 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 143 264 (Polychromatic418967fa.accept_15_3_8_9_1_795 63 143 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 143 264
  (Polychromatic418967fa.accept_15_2_8_9_1_4294 62 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 143 264 (accept_3_4 61 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 143 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 60 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 143 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 59 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 143 264 (accept_3_4 58 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 143 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 57 143 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 143 264
  (Polychromatic418967fa.accept_9_2_8_3_1_181 56 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 55 143 264 11 5 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 54 143 264 (Polychromatic418967fa.accept_20_14_3_4_1_11915 54 143 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 143 264
  (Polychromatic418967fa.accept_17_2_7_9_1_2796 53 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 143 264 (accept_3_4 52 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 143 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 51 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 143 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 50 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 143 264 (accept_3_4 49 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 143 264 (Polychromatic418967fa.accept_15_3_8_9_1_795 48 143 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 143 264
  (Polychromatic418967fa.accept_9_2_8_3_1_181 47 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 143 264 (accept_3_4 46 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 143 264 (Polychromatic418967fa.accept_18_9_17_12_1_462 45 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 44 143 264 11 4 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 43 143 264 (accept_3_4 43 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 143 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 42 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 143 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 41 143 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 143 264 (accept_3_4 40 143 264
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 143 264 (Polychromatic418967fa.accept_10_9_3_4_1_985
  39 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 143 264
  (Polychromatic418967fa.accept_9_2_8_3_1_181 38 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 143 264 (accept_3_4 37 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 143 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 36 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 143 264 (Polychromatic418967fa.accept_25_10_18_14_1_16154 35 143 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 143 264 (accept_3_4 34 143 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 143 264 11 3 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 143 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 32
  143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 143 264 (accept_3_4 31
  143 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 143 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 30 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 143 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 29 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 143 264 (accept_3_4 28 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 143 264 (Polychromatic418967fa.accept_10_7_3_4_1_978 27 143 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 143 264
  (Polychromatic418967fa.accept_19_7_10_17_1_8088 26 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 143 264 (accept_3_4 25 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 143 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 24 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 143 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 23 143 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 143 264 11 2 13 24 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 143 264
  (Polychromatic418967fa.accept_19_2_10_17_1_3876 21 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 143 264 (Polychromatic418967fa.accept_9_2_8_3_1_181 20 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 143 264 (accept_3_4 19 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 143 264 (Polychromatic418967fa.accept_15_3_8_9_1_795 18 143 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 143 264
  (Polychromatic418967fa.accept_10_7_3_4_1_978 17 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 143 264 (accept_3_4 16 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 143 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 15 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 143 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 14 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 143 264 (accept_3_4 13 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 143 264 (Polychromatic418967fa.accept_16_12_15_8_1_4586 12 143 264
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 11 143 264 11 1 13 24 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 10 143 264 (accept_3_4 10
  143 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 143 264
  (Polychromatic418967fa.accept_7_2_3_5_1_34 9 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 143 264 (Polychromatic418967fa.accept_7_1_3_5_1_33 8 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 143 264 (accept_3_4 7 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 143 264 (Polychromatic418967fa.accept_9_6_8_3_1_183 6 143 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 143 264 (Polychromatic418967fa.accept_9_5_8_3_1_437 5
  143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 143 264 (accept_3_4 4 143
  264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 143 264
  (Polychromatic418967fa.accept_15_3_8_9_1_795 3 143 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 143 264 (Polychromatic418967fa.accept_7_2_3_5_1_34 2 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 143 264 (accept_3_4 1 143 264 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 143
  264))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 123 142 264 (Eq.refl Bool.true) (allA_succ_of_gcd 122 142 264 2 61 71 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 121 142 264
  (Polychromatic418967fa.accept_9_4_7_3_1_43 121 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 120 142 264 2 60 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 119 142 264 (accept_3_5 119 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 118 142 264 2 59 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 117 142 264 (Polychromatic418967fa.accept_10_7_2_4_1_569 117 142 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 116 142 264 2 58 71 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 142 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 115 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 142 264 2 57 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 142 264 (accept_3_5 113 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 142 264 2 56 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 142 264 (Polychromatic418967fa.accept_13_7_12_4_1_450 111 142 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 142 264 2 55 71 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 142 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 109 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 142 264 2 54 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 142 264 (accept_3_5 107 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 142 264 2 53 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 105 142 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 105 142 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 142 264 2 52 71 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 142 264
  (Polychromatic418967fa.accept_9_4_7_3_1_43 103 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 142 264 2 51 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 142 264 (accept_3_5 101 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 142 264 2 50 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 142 264 (Polychromatic418967fa.accept_13_8_12_4_1_4858 99 142 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 142 264 2 49 71 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 142 264
  (Polychromatic418967fa.accept_10_7_2_4_1_569 97 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 142 264 2 48 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 142 264 (accept_3_5 95 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 142 264 2 47 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 142 264 (Polychromatic418967fa.accept_13_2_12_4_1_943 93 142 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 142 264 2 46 71 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 142 264
  (Polychromatic418967fa.accept_9_1_7_3_1_41 91 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 142 264 2 45 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 142 264 (accept_3_5 89 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 142 264 2 44 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 142 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 87 142 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 142 264 2 43 71 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 142 264
  (Polychromatic418967fa.accept_9_4_7_3_1_43 85 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 142 264 2 42 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 142 264 (accept_3_5 83 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 142 264 2 41 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 142 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 81 142 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 142 264 2 40 71 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 142 264
  (Polychromatic418967fa.accept_20_19_2_4_1_2057 79 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 142 264 2 39 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 142 264 (accept_3_5 77 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 142 264 2 38 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 142 264 (Polychromatic418967fa.accept_20_15_2_4_1_11882 75 142 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 142 264 2 37 71 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 142 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 73 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 142 264 2 36 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 142 264 (accept_3_5 71 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 142 264 2 35 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 142 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 69 142 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 142 264 2 34 71 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 142 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 67 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 142 264 2 33 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 142 264 (accept_3_5 65 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 142 264 2 32 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 142 264 (Polychromatic418967fa.accept_13_11_12_4_1_3945 63 142 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 142 264 2 31 71 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 142 264
  (Polychromatic418967fa.accept_15_1_7_9_1_20 61 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 142 264 2 30 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 142 264 (accept_3_5 59 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 142 264 2 29 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 142 264 (Polychromatic418967fa.accept_10_7_2_4_1_569 57 142 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 142 264 2 28 71 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 142 264
  (Polychromatic418967fa.accept_9_1_7_3_1_41 55 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 142 264 2 27 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 142 264 (accept_3_5 53 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 142 264 2 26 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 142 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 51 142 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 142 264 2 25 71 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 142 264
  (Polychromatic418967fa.accept_9_4_7_3_1_43 49 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 142 264 2 24 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 142 264 (accept_3_5 47 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 142 264 2 23 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 142 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 45 142 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 142 264 2 22 71 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 142 264
  (Polychromatic418967fa.accept_15_13_7_9_1_3210 43 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 142 264 2 21 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 142 264 (accept_3_5 41 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 142 264 2 20 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 142 264 (Polychromatic418967fa.accept_7_4_2_5_1_527 39 142 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 142 264 2 19 71 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 142 264
  (Polychromatic418967fa.accept_9_1_7_3_1_41 37 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 142 264 2 18 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 142 264 (accept_3_5 35 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 142 264 2 17 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 142 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 33 142 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 142 264 2 16 71 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 142 264
  (Polychromatic418967fa.accept_7_3_2_5_1_147 31 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 142 264 2 15 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 142 264 (accept_3_5 29 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 142 264 2 14 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 27 142 264 (Polychromatic418967fa.accept_10_7_2_4_1_569 27 142 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 142 264 2 13 71 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 142 264
  (Polychromatic418967fa.accept_7_4_2_5_1_527 25 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 142 264 2 12 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 142 264 (accept_3_5 23 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 142 264 2 11 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 142 264 (Polychromatic418967fa.accept_13_8_12_4_1_4858 21 142 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 142 264 2 10 71 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 142 264
  (Polychromatic418967fa.accept_9_1_7_3_1_41 19 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 142 264 2 9 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 142 264 (accept_3_5 17 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 142 264 2 8 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 15 142 264 (Polychromatic418967fa.accept_9_6_7_3_1_436 15 142 264 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 142 264 2 7 71 132 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 142 264
  (Polychromatic418967fa.accept_9_4_7_3_1_43 13 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 142 264 2 6 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 142 264 (accept_3_5 11 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 142 264 2 5 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 142 264 (Polychromatic418967fa.accept_18_9_16_12_1_1143 9 142 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 142 264 2 4 71 132 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 142 264
  (Polychromatic418967fa.accept_10_7_2_4_1_569 7 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 142 264 2 3 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 142 264 (accept_3_5 5 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 142
  264 2 2 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3
  142 264 (Polychromatic418967fa.accept_7_3_2_5_1_147 3 142 264 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 2 142 264 2 1 71 132 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 1 142 264 (Polychromatic418967fa.accept_9_1_7_3_1_41 1 142 264 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 142
  264)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (Polychromatic418967fa.branch_264_segment_001))))))))))))))))))))))))))))))))))))))))))))))))))


