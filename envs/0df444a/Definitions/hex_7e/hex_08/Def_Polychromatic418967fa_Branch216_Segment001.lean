-- Prove2me | Definitions.hex_7e.hex_08.Def_Polychromatic418967fa_Branch216_Segment001
-- name    : Polychromatic418967fa_Branch216_Segment001
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:36:48.956158+00:00
-- url     : https://prove2.me/theorems/7e086a15-0880-4c1d-a125-e487e1dd3acd
-- title:
--   Polychromatic branch proof segment
-- statement:
--   Checked segment of the pinned Polychromatic branch proof. Kernel types, definition values and allowed axioms match the original proof.
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/FourThree/Compute.lean

import Definitions.hex_c1.hex_a3.Def_Polychromatic418967fa_Helpers016
import Definitions.hex_fc.hex_df.Def_Polychromatic418967fa_Branch216_Segment000
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.defProp false

def Polychromatic418967fa.branch_216_segment_001 : allB 158 216 :=
  allB_succ' 60 157 216 (Eq.refl Bool.true) (allA_succ_of_accept 59 157 216 (accept_3_5 59 157 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 157 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 58 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 157 216
  (Polychromatic418967fa.accept_13_5_1_8_1_1115 57 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 157 216 (accept_3_5 56 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 157 216 (Polychromatic418967fa.accept_19_17_5_7_1_5896 55 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 157 216 (Polychromatic418967fa.accept_11_10_3_7_1_2564 54 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 157 216 (accept_3_5 53 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 157 216 (Polychromatic418967fa.accept_14_10_3_6_1_2728 52 157
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 157 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 51 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 157 216 (accept_3_5 50 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 157 216 (Polychromatic418967fa.accept_46_3_19_32_1_12836 49 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 157 216 (Polychromatic418967fa.accept_11_4_3_7_1_828 48 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 157 216 (accept_3_5 47 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 157 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 46 157 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 157 216
  (Polychromatic418967fa.accept_13_6_1_8_1_1116 45 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 157 216 (accept_3_5 44 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 157 216 (Polychromatic418967fa.accept_10_3_7_6_1_659 43 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 157 216 (Polychromatic418967fa.accept_15_12_7_6_1_4013 42 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 157 216 (accept_3_5 41 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 157 216 (Polychromatic418967fa.accept_19_2_5_7_1_10021 40 157
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 157 216
  (Polychromatic418967fa.accept_7_4_3_6_1_340 39 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 157 216 (accept_3_5 38 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 157 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 37 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 157 216 (Polychromatic418967fa.accept_16_4_13_8_1_3424 36 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 157 216 (accept_3_5 35 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 157 216 (Polychromatic418967fa.accept_25_9_7_16_1_9220 34 157
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 157 216
  (Polychromatic418967fa.accept_10_3_7_6_1_659 33 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 157 216 (accept_3_5 32 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 157 216 (Polychromatic418967fa.accept_10_1_7_6_1_91 31 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 157 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 30 157 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 157 216 (accept_3_5 29 157 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 157 216 (Polychromatic418967fa.accept_15_13_7_6_1_682 28 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 157 216
  (Polychromatic418967fa.accept_15_12_7_6_1_4013 27 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 157 216 (accept_3_5 26 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 157 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 25 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 157 216 (Polychromatic418967fa.accept_13_11_1_8_1_1776 24 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 157 216 (accept_3_5 23 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 157 216 (Polychromatic418967fa.accept_13_9_1_8_1_1742 22 157
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 157 216
  (Polychromatic418967fa.accept_10_1_7_6_1_91 21 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 157 216 (accept_3_5 20 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 157 216 (Polychromatic418967fa.accept_13_6_1_8_1_1116 19 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 157 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 18 157 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 157 216 (accept_3_5 17 157 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 157 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 16 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 157 216
  (Polychromatic418967fa.accept_11_4_3_7_1_828 15 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 157 216 (accept_3_5 14 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 157 216 (Polychromatic418967fa.accept_10_3_7_6_1_659 13 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 157 216 (Polychromatic418967fa.accept_13_12_1_8_1_1779 12 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 157 216 (accept_3_5 11 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 157 216 (Polychromatic418967fa.accept_11_10_3_7_1_2564 10 157
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 157 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 9 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 157 216 (accept_3_5 8 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  157 216 (Polychromatic418967fa.accept_13_7_1_8_1_1778 7 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 157 216 (Polychromatic418967fa.accept_13_6_1_8_1_1116 6 157 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 157 216 (accept_3_5 5 157 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 157 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 4 157 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 157 216
  (Polychromatic418967fa.accept_10_3_7_6_1_659 3 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 157 216 (accept_3_5 2 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  157 216 (Polychromatic418967fa.accept_10_1_7_6_1_91 1 157 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 157 216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 61 156 216
  (Eq.refl Bool.true) (allA_succ_of_gcd 60 156 216 12 5 13 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 156 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 59 156 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 156 216 2 29 78 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 156 216 3 19 52 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 156 216 4 14 39
  54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 156 216
  (Polychromatic418967fa.accept_16_7_12_8_1_2450 55 156 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 156 216 6 9 26 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 156 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 53 156 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 156 216 4 13 39 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 156 216 3 17 52 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 156 216 2 25 78 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 156 216
  (Polychromatic418967fa.accept_16_1_12_8_1_2405 49 156 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 156 216 12 4 13 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 156 216 (Polychromatic418967fa.accept_16_15_12_8_1_4585 47 156 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 156 216 2 23 78 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 156 216 3 15 52 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 156 216 4 11 39 54
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 156 216
  (Polychromatic418967fa.accept_7_1_2_6_1_55 43 156 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 156 216 6 7 26 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 156 216 (Polychromatic418967fa.accept_16_9_12_8_1_1554 41 156 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 156 216 4 10 39 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 156 216 3 13 52 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 156 216 2 19 78 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 156 216
  (Polychromatic418967fa.accept_16_5_12_8_1_2521 37 156 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 156 216 12 3 13 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 156 216 (Polychromatic418967fa.accept_16_3_12_8_1_808 35 156 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 156 216 2 17 78 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 156 216 3 11 52 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 156 216 4 8 39 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 156 216
  (Polychromatic418967fa.accept_7_3_2_6_1_56 31 156 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 156 216 6 5 26 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 156 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 29 156 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 156 216 4 7 39 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 156 216 3 9 52 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 156 216 2 13 78 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 156 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 25 156 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 156 216 12 2 13 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 156 216 (Polychromatic418967fa.accept_16_7_12_8_1_2450 23 156 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 156 216 2 11 78 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 156 216 3 7 52 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 156 216 4 5 39 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 156 216
  (Polychromatic418967fa.accept_16_3_12_8_1_808 19 156 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 156 216 6 3 26 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 156 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 17 156 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 156 216 4 4 39 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 156 216 3 5 52 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 156 216 2 7 78 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 156 216
  (Polychromatic418967fa.accept_16_13_12_8_1_2451 13 156 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 156 216 12 1 13 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 156 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 11 156 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 156 216 2 5 78 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 156 216 3 3 52 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 156 216 4 2 39 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 156 216
  (Polychromatic418967fa.accept_16_7_12_8_1_2450 7 156 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 156 216 6 1 26 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 156 216 (Polychromatic418967fa.accept_16_5_12_8_1_2521 5 156 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 156 216 4 1 39 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 156 216 3 1 52 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 156 216 2 1 78 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 156 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 1 156 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 156
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 62 155 216 (Eq.refl Bool.true)
  (allA_succ_of_accept 61 155 216 (accept_3_4 61 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 155 216 (Polychromatic418967fa.accept_16_12_11_8_1_832 60 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 155 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 59 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 155 216 (accept_3_4 58 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 155 216 (Polychromatic418967fa.accept_13_5_12_8_1_198 57 155
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 155 216
  (Polychromatic418967fa.accept_13_4_12_8_1_197 56 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 155 216 (accept_3_4 55 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 155 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 54 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 155 216 (Polychromatic418967fa.accept_13_1_12_8_1_1818 53 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 155 216 (accept_3_4 52 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 155 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 51 155 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 155 216
  (Polychromatic418967fa.accept_11_6_1_7_1_1315 50 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 155 216 (accept_3_4 49 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 155 216 (Polychromatic418967fa.accept_13_9_12_8_1_570 48 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 155 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 47 155 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 155 216 (accept_3_4 46 155 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 155 216 (Polychromatic418967fa.accept_16_13_11_8_1_2449 45 155 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 155 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 44 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 155 216 (accept_3_4 43 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 155 216 (Polychromatic418967fa.accept_15_12_5_6_1_2148 42 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 155 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 41 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 155 216 (accept_3_4 40 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 155 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 39 155
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 155 216
  (Polychromatic418967fa.accept_17_4_2_12_1_6554 38 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 155 216 (accept_3_4 37 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 155 216 (Polychromatic418967fa.accept_13_10_12_8_1_2550 36 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 155 216 (Polychromatic418967fa.accept_13_9_12_8_1_570 35 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 155 216 (accept_3_4 34 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 155 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 33 155 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 155 216
  (Polychromatic418967fa.accept_19_13_3_7_1_4423 32 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 155 216 (accept_3_4 31 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 155 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 30 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 155 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 29 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 155 216 (accept_3_4 28 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 155 216 (Polychromatic418967fa.accept_13_1_12_8_1_1818 27 155
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 155 216
  (Polychromatic418967fa.accept_7_5_1_6_1_163 26 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 155 216 (accept_3_4 25 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 155 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 24 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 155 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 23 155 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 155 216 (accept_3_4 22 155 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 155 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 21 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 155 216
  (Polychromatic418967fa.accept_13_7_12_8_1_199 20 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 155 216 (accept_3_4 19 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 155 216 (Polychromatic418967fa.accept_13_5_12_8_1_198 18 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 155 216 (Polychromatic418967fa.accept_11_6_1_7_1_1315 17 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 155 216 (accept_3_4 16 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 155 216 (Polychromatic418967fa.accept_19_15_3_7_1_5875 15 155
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 155 216
  (Polychromatic418967fa.accept_10_4_5_6_1_651 14 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 155 216 (accept_3_4 13 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 155 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 12 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 155 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 11 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 155 216 (accept_3_4 10 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 155 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 9 155 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 155 216
  (Polychromatic418967fa.accept_22_8_1_18_1_12835 8 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 155 216 (accept_3_4 7 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  155 216 (Polychromatic418967fa.accept_11_6_1_7_1_1315 6 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 155 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 5 155 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 155 216 (accept_3_4 4 155 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 155 216 (Polychromatic418967fa.accept_15_3_5_6_1_4005 3 155 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 155 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 2 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 155 216 (accept_3_4 1 155 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 155
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 63 154 216 (Eq.refl Bool.true)
  (allA_succ_of_gcd 62 154 216 2 31 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 154 216 (Polychromatic418967fa.accept_13_9_11_8_1_195 61 154 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 154 216 2 30 77 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 154 216 (accept_3_5 59 154 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 154 216 2 29 77 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 154 216
  (Polychromatic418967fa.accept_17_6_1_12_1_4115 57 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 154 216 2 28 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 154 216 (Polychromatic418967fa.accept_10_5_4_6_1_319 55 154 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 154 216 2 27 77 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 154 216 (accept_3_5 53 154 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 154 216 2 26 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 154 216 (Polychromatic418967fa.accept_19_13_2_7_1_8738
  51 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 154 216 2 25 77 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 154 216
  (Polychromatic418967fa.accept_13_10_11_8_1_1770 49 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 48 154 216 2 24 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 47 154 216 (accept_3_5 47 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 154 216 2 23 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 154 216 (Polychromatic418967fa.accept_10_5_4_6_1_319 45 154 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 154 216 2 22 77 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 154 216
  (Polychromatic418967fa.accept_13_4_11_8_1_1768 43 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 154 216 2 21 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 154 216 (accept_3_5 41 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 154 216 2 20 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 154 216 (Polychromatic418967fa.accept_15_9_4_6_1_3075 39 154 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 154 216 2 19 77 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 154 216
  (Polychromatic418967fa.accept_21_16_7_6_1_6687 37 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 154 216 2 18 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 154 216 (accept_3_5 35 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 154 216 2 17 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 154 216 (Polychromatic418967fa.accept_17_16_1_12_1_6584 33 154 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 154 216 2 16 77 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 154 216
  (Polychromatic418967fa.accept_25_6_4_16_1_12834 31 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 30 154 216 2 15 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 154 216 (accept_3_5 29 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 154 216 2 14 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 27 154 216 (Polychromatic418967fa.accept_13_1_11_8_1_2562 27 154 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 154 216 2 13 77 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 154 216
  (Polychromatic418967fa.accept_10_5_4_6_1_319 25 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 154 216 2 12 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 154 216 (accept_3_5 23 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 154 216 2 11 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 154 216 (Polychromatic418967fa.accept_28_21_14_20_1_12833 21 154 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 154 216 2 10 77 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 154 216
  (Polychromatic418967fa.accept_13_6_11_8_1_1111 19 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 154 216 2 9 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 154 216 (accept_3_5 17 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 154 216 2 8 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 15 154 216 (Polychromatic418967fa.accept_10_5_4_6_1_319 15 154 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 154 216 2 7 77 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 154 216
  (Polychromatic418967fa.accept_15_13_4_6_1_3046 13 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 154 216 2 6 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 154 216 (accept_3_5 11 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 154 216 2 5 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 154 216 (Polychromatic418967fa.accept_13_9_11_8_1_195 9 154 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 154 216 2 4 77 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 154 216
  (Polychromatic418967fa.accept_23_7_16_9_1_12810 7 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 154 216 2 3 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 154 216 (accept_3_5 5 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 154
  216 2 2 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3
  154 216 (Polychromatic418967fa.accept_13_3_11_8_1_1094 3 154 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 2 154 216 2 1 77 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 1 154 216 (Polychromatic418967fa.accept_13_1_11_8_1_2562 1 154 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 154
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 64 153 216 (Eq.refl Bool.true)
  (allA_succ_of_gcd 63 153 216 9 7 17 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 153 216 (Polychromatic418967fa.accept_25_12_3_16_1_12832 62 153 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 153 216
  (Polychromatic418967fa.accept_14_5_13_6_1_3574 61 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 153 216 3 20 51 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 153 216 (Polychromatic418967fa.accept_10_9_3_6_1_686 59 153 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 153 216 (Polychromatic418967fa.accept_10_8_3_6_1_685
  58 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 153 216 3 19 51 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 153 216
  (Polychromatic418967fa.accept_13_4_10_8_1_1817 56 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 153 216 (Polychromatic418967fa.accept_15_10_3_6_1_3042 55 153 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 153 216 9 6 17 24 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 153 216
  (Polychromatic418967fa.accept_22_9_21_18_1_12831 53 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 153 216 (Polychromatic418967fa.accept_16_4_9_8_1_2509 52 153 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 153 216 3 17 51 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 153 216
  (Polychromatic418967fa.accept_13_11_10_8_1_1804 50 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 153 216 (Polychromatic418967fa.accept_10_9_3_6_1_686 49 153 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 153 216 3 16 51 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 153 216
  (Polychromatic418967fa.accept_10_7_3_6_1_644 47 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 153 216 (Polychromatic418967fa.accept_13_7_10_8_1_567 46 153 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 153 216 9 5 17 24 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 153 216 (Polychromatic418967fa.accept_13_5_10_8_1_1127
  44 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 153 216
  (Polychromatic418967fa.accept_13_4_10_8_1_1817 43 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 153 216 3 14 51 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 153 216 (Polychromatic418967fa.accept_13_2_10_8_1_1126 41 153 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 153 216
  (Polychromatic418967fa.accept_14_12_13_6_1_1140 40 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 39 153 216 3 13 51 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 38 153 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 38 153 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 153 216
  (Polychromatic418967fa.accept_10_7_3_6_1_644 37 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 153 216 9 4 17 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 153 216 (Polychromatic418967fa.accept_14_7_13_6_1_1177 35 153 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 153 216 (Polychromatic418967fa.accept_25_9_3_16_1_12830 34 153
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 153 216 3 11 51 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 153 216
  (Polychromatic418967fa.accept_19_13_1_7_1_5906 32 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 153 216 (Polychromatic418967fa.accept_13_5_10_8_1_1127 31 153 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 153 216 3 10 51 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 153 216 (Polychromatic418967fa.accept_10_9_3_6_1_686
  29 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 153 216
  (Polychromatic418967fa.accept_10_8_3_6_1_685 28 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 153 216 9 3 17 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 153 216 (Polychromatic418967fa.accept_14_12_13_6_1_1140 26 153 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 153 216 (Polychromatic418967fa.accept_11_3_10_7_1_129
  25 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 153 216 3 8 51 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 153 216
  (Polychromatic418967fa.accept_16_7_9_8_1_829 23 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 153 216 (Polychromatic418967fa.accept_29_22_8_13_1_12829 22 153 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 153 216 3 7 51 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 153 216
  (Polychromatic418967fa.accept_13_7_10_8_1_567 20 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 153 216 (Polychromatic418967fa.accept_10_9_3_6_1_686 19 153 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 153 216 9 2 17 24 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 153 216 (Polychromatic418967fa.accept_10_7_3_6_1_644
  17 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 153 216
  (Polychromatic418967fa.accept_15_1_3_6_1_621 16 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 153 216 3 5 51 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 153 216 (Polychromatic418967fa.accept_11_3_10_7_1_129 14 153 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 153 216 (Polychromatic418967fa.accept_19_13_1_7_1_5906 13 153
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 153 216 3 4 51 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 153 216
  (Polychromatic418967fa.accept_13_11_10_8_1_1804 11 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 153 216 (Polychromatic418967fa.accept_15_10_3_6_1_3042 10 153 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 153 216 9 1 17 24 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 153 216
  (Polychromatic418967fa.accept_10_8_3_6_1_685 8 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 153 216 (Polychromatic418967fa.accept_10_7_3_6_1_644 7 153 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 153 216 3 2 51 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 153 216 (Polychromatic418967fa.accept_13_5_10_8_1_1127 5 153 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 153 216
  (Polychromatic418967fa.accept_13_4_10_8_1_1817 4 153 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 153 216 3 1 51 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 153 216 (Polychromatic418967fa.accept_13_2_10_8_1_1126 2 153 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 153 216 (Polychromatic418967fa.accept_15_1_3_6_1_621 1 153 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 153
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 65 152 216 (Eq.refl Bool.true)
  (allA_succ_of_gcd 64 152 216 8 8 19 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 63 152 216 (Polychromatic418967fa.accept_13_11_9_8_1_1125 63 152 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 152 216 2 31 76 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 152 216 (accept_3_4 61 152 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 60 152 216 4 15 38 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 152 216 (Polychromatic418967fa.accept_13_7_9_8_1_188 59 152 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 152 216 2 29 76 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 152 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 57 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 152 216 8 7 19 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 55 152 216 (accept_3_4 55 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54
  152 216 2 27 76 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 152 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 53 152 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 152 216 4 13 38 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 152 216 (Polychromatic418967fa.accept_10_1_2_6_1_638
  51 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 152 216 2 25 76 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 152 216
  (accept_3_4 49 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 152 216 8 6 19 27 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 152 216
  (Polychromatic418967fa.accept_17_13_16_12_1_6562 47 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 46 152 216 2 23 76 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 45 152 216 (Polychromatic418967fa.accept_17_11_16_12_1_1984 45 152 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 152 216 4 11 38 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 152 216 (accept_3_4 43
  152 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 152 216 2 21 76 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 152 216
  (Polychromatic418967fa.accept_10_1_2_6_1_638 41 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 152 216 8 5 19 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 39 152 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 39 152 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 152 216 2 19 76 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 152 216 (accept_3_4 37 152 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 36 152 216 4 9 38 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 152 216 (Polychromatic418967fa.accept_11_2_9_7_1_124 35 152 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 152 216 2 17 76 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 152 216
  (Polychromatic418967fa.accept_13_7_9_8_1_188 33 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 152 216 8 4 19 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 31 152 216 (accept_3_4 31 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30
  152 216 2 15 76 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 152 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 29 152 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 152 216 4 7 38 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 152 216 (Polychromatic418967fa.accept_11_5_9_7_1_411
  27 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 152 216 2 13 76 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 152 216
  (accept_3_4 25 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 152 216 8 3 19 27 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 152 216
  (Polychromatic418967fa.accept_15_8_2_6_1_2125 23 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 152 216 2 11 76 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 152 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 21 152 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 152 216 4 5 38 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 152 216 (accept_3_4 19 152 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 152 216 2 9 76 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 152 216 (Polychromatic418967fa.accept_13_4_9_8_1_1736
  17 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 152 216 8 2 19 27
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 152 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 15 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 152 216 2 7 76 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 152 216 (accept_3_4 13 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 152 216 4 3 38 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 152 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 11 152 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 152 216 2 5 76 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 152 216 (Polychromatic418967fa.accept_22_9_20_18_1_8035
  9 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 152 216 8 1 19 27 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 152 216 (accept_3_4 7
  152 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 152 216 2 3 76 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 152 216
  (Polychromatic418967fa.accept_11_5_9_7_1_411 5 152 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 4 152 216 4 1 38 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 3 152 216 (Polychromatic418967fa.accept_13_3_9_8_1_4202 3 152 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 152 216 2 1 76 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 152 216 (accept_3_4 1 152 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 152 216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 66
  151 216 (Eq.refl Bool.true) (allA_succ_of_accept 65 151 216 (accept_3_5 65 151 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 151 216 (Polychromatic418967fa.accept_28_8_11_20_1_12828 64 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 151 216
  (Polychromatic418967fa.accept_15_3_1_6_1_206 63 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 151 216 (accept_3_5 62 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 151 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 61 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 151 216 (Polychromatic418967fa.accept_16_12_7_8_1_1589 60 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 151 216 (accept_3_5 59 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 151 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 58 151 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 151 216
  (Polychromatic418967fa.accept_10_7_1_6_1_673 57 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 151 216 (accept_3_5 56 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 151 216 (Polychromatic418967fa.accept_10_5_1_6_1_672 55 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 151 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 54 151 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 151 216 (accept_3_5 53 151 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 151 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 52 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 151 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 51 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 151 216 (accept_3_5 50 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 151 216 (Polychromatic418967fa.accept_16_1_7_8_1_3422 49 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 151 216 (Polychromatic418967fa.accept_11_4_8_7_1_819 48 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 151 216 (accept_3_5 47 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 151 216 (Polychromatic418967fa.accept_19_8_18_7_1_3143 46 151
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 151 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 45 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 151 216 (accept_3_5 44 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 151 216 (Polychromatic418967fa.accept_22_21_19_18_1_12827 43 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 151 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 42 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 151 216 (accept_3_5 41 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 151 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 40 151 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 151 216
  (Polychromatic418967fa.accept_15_9_1_6_1_657 39 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 151 216 (accept_3_5 38 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 151 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 37 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 151 216 (Polychromatic418967fa.accept_16_4_7_8_1_5753 36 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 151 216 (accept_3_5 35 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 151 216 (Polychromatic418967fa.accept_19_15_18_7_1_10018 34
  151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 151 216
  (Polychromatic418967fa.accept_7_5_4_6_1_167 33 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 151 216 (accept_3_5 32 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 151 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 31 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 151 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 30 151 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 151 216 (accept_3_5 29 151 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 151 216 (Polychromatic418967fa.accept_16_12_7_8_1_1589 28 151 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 151 216
  (Polychromatic418967fa.accept_10_7_1_6_1_673 27 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 151 216 (accept_3_5 26 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 151 216 (Polychromatic418967fa.accept_10_5_1_6_1_672 25 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 151 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 24 151 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 151 216 (accept_3_5 23 151 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 151 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 22 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 151 216
  (Polychromatic418967fa.accept_20_1_11_16_1_699 21 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 151 216 (accept_3_5 20 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 151 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 19 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 151 216 (Polychromatic418967fa.accept_15_3_1_6_1_206 18 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 151 216 (accept_3_5 17 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 151 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 16 151 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 151 216
  (Polychromatic418967fa.accept_10_5_1_6_1_672 15 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 151 216 (accept_3_5 14 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 151 216 (Polychromatic418967fa.accept_21_13_4_6_1_6668 13 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 151 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 12 151 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 151 216 (accept_3_5 11 151 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 151 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 10 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 151 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 9 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 151 216 (accept_3_5 8 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  151 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 7 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 151 216 (Polychromatic418967fa.accept_19_6_18_7_1_10032 6 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 151 216 (accept_3_5 5 151 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 151 216 (Polychromatic418967fa.accept_11_4_8_7_1_819 4 151 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 151 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 3 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 151 216 (accept_3_5 2 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  151 216 (Polychromatic418967fa.accept_16_1_7_8_1_3422 1 151 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 151 216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 67 150 216
  (Eq.refl Bool.true) (allA_succ_of_gcd 66 150 216 6 11 25 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 150 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 65 150 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 150 216 2 32 75 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 150 216 3 21 50 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 150 216 2 31 75
  108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 150 216
  (Polychromatic418967fa.accept_13_9_7_8_1_1122 61 150 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 150 216 6 10 25 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 150 216 (Polychromatic418967fa.accept_14_3_10_6_1_1136 59 150 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 150 216 2 29 75 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 150 216 3 19 50 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 150 216 2 28 75 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 150 216
  (Polychromatic418967fa.accept_13_3_7_8_1_4192 55 150 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 150 216 6 9 25 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 150 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 53 150 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 150 216 2 26 75 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 150 216 3 17 50 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 150 216 2 25 75 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 150 216
  (Polychromatic418967fa.accept_13_10_7_8_1_1794 49 150 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 150 216 6 8 25 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 150 216 (Polychromatic418967fa.accept_19_9_17_7_1_12793 47 150 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 150 216 2 23 75 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 150 216 3 15 50 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 150 216 2 22 75 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 150 216
  (Polychromatic418967fa.accept_17_9_14_12_1_9177 43 150 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 42 150 216 6 7 25 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 41 150 216 (Polychromatic418967fa.accept_13_2_7_8_1_4221 41 150 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 150 216 2 20 75 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 150 216 3 13 50 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 150 216 2 19 75 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 150 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 37 150 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 150 216 6 6 25 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 150 216 (Polychromatic418967fa.accept_13_9_7_8_1_1122 35 150 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 150 216 2 17 75 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 150 216 3 11 50 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 150 216 2 16 75 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 150 216
  (Polychromatic418967fa.accept_14_3_10_6_1_1136 31 150 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 150 216 6 5 25 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 150 216 (Polychromatic418967fa.accept_13_3_7_8_1_4192 29 150 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 150 216 2 14 75 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 150 216 3 9 50 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 150 216 2 13 75 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 150 216
  (Polychromatic418967fa.accept_7_4_3_6_1_340 25 150 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 150 216 6 4 25 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 150 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 23 150 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 150 216 2 11 75 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 150 216 3 7 50 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 150 216 2 10 75 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 150 216
  (Polychromatic418967fa.accept_20_19_10_16_1_7001 19 150 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 18 150 216 6 3 25 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 17 150 216 (Polychromatic418967fa.accept_14_3_10_6_1_1136 17 150 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 150 216 2 8 75 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 150 216 3 5 50 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 150 216 2 7 75 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 150 216
  (Polychromatic418967fa.accept_19_13_17_7_1_12726 13 150 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 150 216 6 2 25 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 150 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 11 150 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 150 216 2 5 75 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 150 216 3 3 50 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 150 216 2 4 75 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 150 216
  (Polychromatic418967fa.accept_21_7_3_6_1_8322 7 150 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 150 216 6 1 25 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 150 216 (Polychromatic418967fa.accept_19_5_17_7_1_7252 5 150 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 150 216 2 2 75 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 150 216 3 1 50 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 150 216 2 1 75 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 150 216 (Polychromatic418967fa.accept_13_1_7_8_1_1796 1
  150 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 150
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 68 149 216 (Eq.refl Bool.true)
  (allA_succ_of_accept 67 149 216 (accept_3_4 67 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 149 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 66 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 149 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 65 149 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 149 216 (accept_3_4 64 149 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 149 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 63 149 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 149 216
  (Polychromatic418967fa.accept_17_11_13_12_1_1968 62 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 149 216 (accept_3_4 61 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 149 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 60 149 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 149 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 59 149 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 149 216 (accept_3_4 58 149 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 149 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 57
  149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 149 216
  (Polychromatic418967fa.accept_11_1_6_7_1_116 56 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 149 216 (accept_3_4 55 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 149 216 (Polychromatic418967fa.accept_13_2_6_8_1_1092 54 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 149 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 53 149 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 149 216 (accept_3_4 52 149 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 149 216 (Polychromatic418967fa.accept_16_3_5_8_1_4543 51 149 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 149 216
  (Polychromatic418967fa.accept_7_1_2_6_1_55 50 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 149 216 (accept_3_4 49 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 149 216 (Polychromatic418967fa.accept_19_10_16_7_1_10039 48 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 47 149 216 (Polychromatic418967fa.accept_19_9_16_7_1_1056 47 149 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 149 216 (accept_3_4 46 149 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 149 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 45
  149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 149 216
  (Polychromatic418967fa.accept_16_12_5_8_1_2492 44 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 149 216 (accept_3_4 43 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 149 216 (Polychromatic418967fa.accept_19_4_16_7_1_5870 42 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 149 216 (Polychromatic418967fa.accept_13_2_6_8_1_1092 41 149 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 149 216 (accept_3_4 40 149 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 149 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 39 149 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 149 216
  (Polychromatic418967fa.accept_7_3_2_6_1_56 38 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 149 216 (accept_3_4 37 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 149 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 36 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 149 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 35 149 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 149 216 (accept_3_4 34 149 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 149 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 33 149 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 149 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 32 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 149 216 (accept_3_4 31 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 149 216 (Polychromatic418967fa.accept_20_10_9_16_1_8518 30 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 149 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 29 149 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 149 216 (accept_3_4 28 149 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 149 216 (Polychromatic418967fa.accept_13_1_6_8_1_208 27 149 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 149 216
  (Polychromatic418967fa.accept_22_4_17_18_1_12777 26 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 149 216 (accept_3_4 25 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 149 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 24 149 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 149 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 23 149 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 149 216 (accept_3_4 22 149 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 149 216
  (Polychromatic418967fa.accept_19_2_16_7_1_11424 21 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 149 216 (Polychromatic418967fa.accept_15_5_14_6_1_5120 20 149 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 149 216 (accept_3_4 19 149 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 149 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 18 149 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 149 216
  (Polychromatic418967fa.accept_7_3_2_6_1_56 17 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 149 216 (accept_3_4 16 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 149 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 15 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 149 216 (Polychromatic418967fa.accept_13_1_6_8_1_208 14 149 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 149 216 (accept_3_4 13 149 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 149 216 (Polychromatic418967fa.accept_11_1_6_7_1_116 12 149
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 149 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 11 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 149 216 (accept_3_4 10 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  149 216 (Polychromatic418967fa.accept_15_9_14_6_1_3004 9 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 149 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 8 149 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 149 216 (accept_3_4 7 149 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 149 216 (Polychromatic418967fa.accept_19_6_16_7_1_11433 6 149 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 149 216
  (Polychromatic418967fa.accept_10_5_9_6_1_697 5 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 149 216 (accept_3_4 4 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  149 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 3 149 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 149 216 (Polychromatic418967fa.accept_13_2_6_8_1_1092 2 149 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 149 216 (accept_3_4 1 149 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 149 216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  69 148 216 (Eq.refl Bool.true) (allA_succ_of_gcd 68 148 216 4 17 37 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 148 216 (Polychromatic418967fa.accept_15_7_13_6_1_696
  67 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 148 216 2 33 74 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 148 216
  (accept_3_5 65 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 148 216 4 16 37 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 148 216
  (Polychromatic418967fa.accept_10_3_8_6_1_326 63 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 148 216 2 31 74 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 148 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 61 148 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 148 216 4 15 37 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 148 216 (accept_3_5 59 148 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 148 216 2 29 74 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 148 216 (Polychromatic418967fa.accept_16_9_4_8_1_2533
  57 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 148 216 4 14 37 54
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 148 216
  (Polychromatic418967fa.accept_13_3_5_8_1_1099 55 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 148 216 2 27 74 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 148 216 (accept_3_5 53 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 148 216 4 13 37 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 148 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 51 148 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 148 216 2 25 74 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 148 216
  (Polychromatic418967fa.accept_13_10_5_8_1_2555 49 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 148 216 4 12 37 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 148 216 (accept_3_5 47 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 148 216 2 23 74 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 148 216 (Polychromatic418967fa.accept_16_13_4_8_1_4557 45 148 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 148 216 4 11 37 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 148 216
  (Polychromatic418967fa.accept_10_3_8_6_1_326 43 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 148 216 2 21 74 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 148 216 (accept_3_5 41 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 148 216 4 10 37 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 148 216 (Polychromatic418967fa.accept_16_7_4_8_1_2487 39 148 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 148 216 2 19 74 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 148 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 37 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 148 216 4 9 37 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 148 216 (accept_3_5 35 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34
  148 216 2 17 74 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 33 148 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 33 148 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 148 216 4 8 37 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 148 216 (Polychromatic418967fa.accept_11_9_5_7_1_815
  31 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 148 216 2 15 74 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 148 216
  (accept_3_5 29 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 148 216 4 7 37 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 148 216
  (Polychromatic418967fa.accept_13_1_5_8_1_207 27 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 148 216 2 13 74 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 148 216 (Polychromatic418967fa.accept_13_12_5_8_1_1101 25 148 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 148 216 4 6 37 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 148 216 (accept_3_5 23 148 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 148 216 2 11 74 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 148 216
  (Polychromatic418967fa.accept_14_7_8_6_1_1164 21 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 148 216 4 5 37 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 148 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 19 148 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 148 216 2 9 74 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 148 216 (accept_3_5 17 148 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 16 148 216 4 4 37 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 148 216 (Polychromatic418967fa.accept_16_15_4_8_1_1562 15 148
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 148 216 2 7 74 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 148 216
  (Polychromatic418967fa.accept_10_3_8_6_1_326 13 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 148 216 4 3 37 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 148 216 (accept_3_5 11 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10
  148 216 2 5 74 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 9 148 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 9 148 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 148 216 4 2 37 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 148 216 (Polychromatic418967fa.accept_14_7_8_6_1_1164 7 148 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 148 216 2 3 74 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 148 216 (accept_3_5 5
  148 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 148 216 4 1 37 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 148 216
  (Polychromatic418967fa.accept_10_3_8_6_1_326 3 148 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 148 216 2 1 74 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 148 216 (Polychromatic418967fa.accept_13_1_5_8_1_207 1 148 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 148 216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 70 147 216 (Eq.refl Bool.true) (allA_succ_of_gcd 69 147 216 3 23 49 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 147 216
  (Polychromatic418967fa.accept_16_4_3_8_1_2486 68 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 147 216 (Polychromatic418967fa.accept_15_7_12_6_1_1327 67 147 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 147 216 3 22 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 147 216 (Polychromatic418967fa.accept_15_5_12_6_1_639
  65 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 147 216
  (Polychromatic418967fa.accept_13_12_4_8_1_1120 64 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 147 216 3 21 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 147 216 (Polychromatic418967fa.accept_13_10_4_8_1_2570 62 147 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 147 216
  (Polychromatic418967fa.accept_10_1_7_6_1_91 61 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 147 216 3 20 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 147 216 (Polychromatic418967fa.accept_16_11_3_8_1_4597 59 147 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 147 216
  (Polychromatic418967fa.accept_11_3_4_7_1_114 58 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 57 147 216 3 19 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 56 147 216 (Polychromatic418967fa.accept_19_18_14_7_1_5864 56 147 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 147 216
  (Polychromatic418967fa.accept_14_13_7_6_1_3525 55 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 147 216 3 18 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 147 216 (Polychromatic418967fa.accept_10_3_7_6_1_659 53 147 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 147 216 (Polychromatic418967fa.accept_11_8_4_7_1_1303
  52 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 147 216 3 17 49 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 147 216
  (Polychromatic418967fa.accept_13_11_4_8_1_1098 50 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 147 216 (Polychromatic418967fa.accept_13_10_4_8_1_2570 49 147 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 147 216 3 16 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 147 216 (Polychromatic418967fa.accept_11_3_4_7_1_114
  47 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 147 216
  (Polychromatic418967fa.accept_19_8_14_7_1_10047 46 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 45 147 216 3 15 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 44 147 216 (Polychromatic418967fa.accept_16_12_3_8_1_5729 44 147 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 147 216
  (Polychromatic418967fa.accept_10_3_7_6_1_659 43 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 147 216 3 14 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 147 216 (Polychromatic418967fa.accept_10_1_7_6_1_91 41 147 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 147 216
  (Polychromatic418967fa.accept_15_10_12_6_1_3000 40 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 39 147 216 3 13 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 38 147 216 (Polychromatic418967fa.accept_13_12_4_8_1_1120 38 147 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 147 216
  (Polychromatic418967fa.accept_13_11_4_8_1_1098 37 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 147 216 3 12 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 147 216 (Polychromatic418967fa.accept_13_9_4_8_1_1752 35 147 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 147 216
  (Polychromatic418967fa.accept_19_15_14_7_1_2044 34 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 33 147 216 3 11 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 32 147 216 (Polychromatic418967fa.accept_15_2_12_6_1_3063 32 147 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 147 216
  (Polychromatic418967fa.accept_10_1_7_6_1_91 31 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 147 216 3 10 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 147 216 (Polychromatic418967fa.accept_14_1_7_6_1_3604 29 147 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 147 216
  (Polychromatic418967fa.accept_16_12_3_8_1_5729 28 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 147 216 3 9 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 147 216 (Polychromatic418967fa.accept_20_6_7_16_1_5437 26 147 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 147 216 (Polychromatic418967fa.accept_11_3_4_7_1_114 25 147
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 147 216 3 8 49 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 147 216
  (Polychromatic418967fa.accept_10_3_7_6_1_659 23 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 147 216 (Polychromatic418967fa.accept_13_9_4_8_1_1752 22 147 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 147 216 3 7 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 147 216 (Polychromatic418967fa.accept_15_5_12_6_1_639
  20 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 147 216
  (Polychromatic418967fa.accept_11_8_4_7_1_1303 19 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 147 216 3 6 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 147 216 (Polychromatic418967fa.accept_15_2_12_6_1_3063 17 147 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 147 216 (Polychromatic418967fa.accept_17_16_11_12_1_2008 16
  147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 147 216 3 5 49 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 147 216
  (Polychromatic418967fa.accept_11_3_4_7_1_114 14 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 147 216 (Polychromatic418967fa.accept_10_3_7_6_1_659 13 147 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 147 216 3 4 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 147 216 (Polychromatic418967fa.accept_10_1_7_6_1_91 11
  147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 147 216
  (Polychromatic418967fa.accept_13_10_4_8_1_2570 10 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 9 147 216 3 3 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 8 147 216 (Polychromatic418967fa.accept_11_8_4_7_1_1303 8 147 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 147 216 (Polychromatic418967fa.accept_15_7_12_6_1_1327 7 147
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 147 216 3 2 49 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 147 216
  (Polychromatic418967fa.accept_15_5_12_6_1_639 5 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 147 216 (Polychromatic418967fa.accept_16_4_3_8_1_2486 4 147 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 147 216 3 1 49 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 147 216 (Polychromatic418967fa.accept_15_2_12_6_1_3063 2 147 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 147 216
  (Polychromatic418967fa.accept_10_1_7_6_1_91 1 147 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 147 216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 71 146 216
  (Eq.refl Bool.true) (allA_succ_of_gcd 70 146 216 2 35 73 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 146 216 (Polychromatic418967fa.accept_15_9_11_6_1_637 69 146
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 146 216 2 34 73 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 146 216 (accept_3_4 67
  146 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 146 216 2 33 73 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 146 216
  (Polychromatic418967fa.accept_11_10_3_7_1_2564 65 146 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 146 216 2 32 73 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 146 216 (Polychromatic418967fa.accept_13_11_3_8_1_1786 63 146 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 146 216 2 31 73 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 146 216 (accept_3_4 61 146 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 146 216 2 30 73 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 146 216
  (Polychromatic418967fa.accept_11_4_3_7_1_828 59 146 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 146 216 2 29 73 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 146 216 (Polychromatic418967fa.accept_13_5_3_8_1_1117 57 146 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 146 216 2 28 73 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 146 216 (accept_3_4 55 146 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 146 216 2 27 73 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 146 216
  (Polychromatic418967fa.accept_17_2_10_12_1_7915 53 146 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 52 146 216 2 26 73 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 51 146 216 (Polychromatic418967fa.accept_20_11_6_16_1_8481 51 146 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 146 216 2 25 73 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 146 216 (accept_3_4 49
  146 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 146 216 2 24 73 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 146 216
  (Polychromatic418967fa.accept_15_2_11_6_1_2135 47 146 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 146 216 2 23 73 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 146 216 (Polychromatic418967fa.accept_21_3_20_6_1_5126 45 146 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 146 216 2 22 73 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 146 216 (accept_3_4 43 146 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 146 216 2 21 73 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 146 216
  (Polychromatic418967fa.accept_19_3_13_7_1_7245 41 146 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 146 216 2 20 73 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 146 216 (Polychromatic418967fa.accept_15_9_11_6_1_637 39 146 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 146 216 2 19 73 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 146 216 (accept_3_4 37 146 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 146 216 2 18 73 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 146 216
  (Polychromatic418967fa.accept_13_9_3_8_1_573 35 146 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 146 216 2 17 73 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 146 216 (Polychromatic418967fa.accept_13_7_3_8_1_1750 33 146 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 146 216 2 16 73 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 146 216 (accept_3_4 31 146 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 146 216 2 15 73 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 146 216
  (Polychromatic418967fa.accept_22_7_14_18_1_3235 29 146 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 28 146 216 2 14 73 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 27 146 216 (Polychromatic418967fa.accept_20_7_6_16_1_11369 27 146 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 146 216 2 13 73 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 146 216 (accept_3_4 25
  146 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 146 216 2 12 73 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 146 216
  (Polychromatic418967fa.accept_17_6_10_12_1_4129 23 146 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 22 146 216 2 11 73 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 21 146 216 (Polychromatic418967fa.accept_11_10_3_7_1_2564 21 146 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 146 216 2 10 73 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 146 216 (accept_3_4 19 146 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 146 216 2 9 73 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 146 216
  (Polychromatic418967fa.accept_15_2_11_6_1_2135 17 146 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 146 216 2 8 73 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 15 146 216 (Polychromatic418967fa.accept_11_4_3_7_1_828 15 146 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 146 216 2 7 73 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 146 216 (accept_3_4 13 146 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 146 216 2 6 73 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 146 216 (Polychromatic418967fa.accept_13_11_3_8_1_1786
  11 146 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 146 216 2 5 73 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 146 216
  (Polychromatic418967fa.accept_13_9_3_8_1_573 9 146 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 146 216 2 4 73 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 146 216 (accept_3_4 7 146 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 146
  216 2 3 73 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  146 216 (Polychromatic418967fa.accept_13_5_3_8_1_1117 5 146 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 146 216 2 2 73 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 146 216 (Polychromatic418967fa.accept_15_3_11_6_1_3083 3 146 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 146 216 2 1 73 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 146 216 (accept_3_4 1 146 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 146
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 72 145 216 (Eq.refl Bool.true)
  (allA_succ_of_accept 71 145 216 (accept_3_5 71 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 145 216 (Polychromatic418967fa.accept_20_10_5_16_1_7004 70 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 145 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 69 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 145 216 (accept_3_5 68 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 145 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 67 145 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 145 216
  (Polychromatic418967fa.accept_21_3_19_6_1_5081 66 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 145 216 (accept_3_5 65 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 145 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 64 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 145 216 (Polychromatic418967fa.accept_15_3_10_6_1_632 63 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 145 216 (accept_3_5 62 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 145 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 61 145
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 145 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 60 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 145 216 (accept_3_5 59 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 145 216 (Polychromatic418967fa.accept_13_6_2_8_1_1782 58 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 145 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 57 145 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 145 216 (accept_3_5 56 145 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 145 216 (Polychromatic418967fa.accept_14_13_5_6_1_2747 55 145 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 145 216
  (Polychromatic418967fa.accept_10_4_5_6_1_651 54 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 145 216 (accept_3_5 53 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 145 216 (Polychromatic418967fa.accept_16_4_1_8_1_835 52 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 145 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 51 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 145 216 (accept_3_5 50 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 145 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 49 145
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 145 216
  (Polychromatic418967fa.accept_15_3_10_6_1_632 48 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 145 216 (accept_3_5 47 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 145 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 46 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 145 216 (Polychromatic418967fa.accept_13_6_2_8_1_1782 45 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 145 216 (accept_3_5 44 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 145 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 43 145 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 145 216
  (Polychromatic418967fa.accept_11_9_2_7_1_1298 42 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 145 216 (accept_3_5 41 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 145 216 (Polychromatic418967fa.accept_28_12_5_20_1_12826 40 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 145 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 39 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 145 216 (accept_3_5 38 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 145 216 (Polychromatic418967fa.accept_19_18_12_7_1_4432 37 145
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 145 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 36 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 145 216 (accept_3_5 35 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 145 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 34 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 145 216 (Polychromatic418967fa.accept_13_7_2_8_1_1746 33 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 145 216 (accept_3_5 32 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 145 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 31 145
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 145 216
  (Polychromatic418967fa.accept_19_11_12_7_1_3188 30 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 145 216 (accept_3_5 29 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 145 216 (Polychromatic418967fa.accept_16_12_1_8_1_5767 28 145 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 145 216 (Polychromatic418967fa.accept_14_13_5_6_1_2747 27 145
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 145 216 (accept_3_5 26 145
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 145 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 25 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 145 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 24 145 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 145 216 (accept_3_5 23 145 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 145 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 22 145 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 145 216 (Polychromatic418967fa.accept_10_1_5_6_1_649
  21 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 145 216 (accept_3_5 20
  145 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 145 216
  (Polychromatic418967fa.accept_10_9_5_6_1_691 19 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 145 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 18 145 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 145 216 (accept_3_5 17 145 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 145 216 (Polychromatic418967fa.accept_15_1_10_6_1_631 16 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 145 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 15 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 145 216 (accept_3_5 14 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 145 216 (Polychromatic418967fa.accept_14_13_5_6_1_2747 13 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 145 216 (Polychromatic418967fa.accept_15_12_10_6_1_2134 12 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 145 216 (accept_3_5 11 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 145 216 (Polychromatic418967fa.accept_13_10_2_8_1_2603 10 145
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 145 216
  (Polychromatic418967fa.accept_10_9_5_6_1_691 9 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 145 216 (accept_3_5 8 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  145 216 (Polychromatic418967fa.accept_13_7_2_8_1_1746 7 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 145 216 (Polychromatic418967fa.accept_13_6_2_8_1_1782 6 145 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 145 216 (accept_3_5 5 145 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 145 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 4 145 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 145 216
  (Polychromatic418967fa.accept_15_3_10_6_1_632 3 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 145 216 (accept_3_5 2 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  145 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 1 145 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 145 216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 73
  144 216 (Eq.refl Bool.true) (allA_succ_of_gcd 72 144 216 72 1 2 3 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 144 216 (Polychromatic418967fa.accept_13_6_1_8_1_1116 71 144
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 144 216 2 35 72 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 144 216 3 23 48 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 144 216 4 17 36
  54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 144 216
  (Polychromatic418967fa.accept_21_4_18_6_1_12825 67 144 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 66 144 216 6 11 24 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 65 144 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 65 144 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 144 216 8 8 18 27 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 144 216 9 7 16 24 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 144 216 2 31 72 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 144 216
  (Polychromatic418967fa.accept_7_5_4_6_1_167 61 144 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 144 216 12 5 12 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 144 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 59 144 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 144 216 2 29 72 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 144 216 3 19 48 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 144 216 8 7 18 27 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 144 216
  (Polychromatic418967fa.accept_10_5_4_6_1_319 55 144 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 144 216 18 3 8 12 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 144 216 (Polychromatic418967fa.accept_19_15_11_7_1_8711 53 144 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 144 216 4 13 36 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 144 216 3 17 48 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 144 216 2 25 72 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 144 216
  (Polychromatic418967fa.accept_15_4_9_6_1_627 49 144 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 144 216 24 2 6 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 144 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 47 144 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 144 216 2 23 72 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 144 216 9 5 16 24 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 144 216 4 11 36 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 144 216
  (Polychromatic418967fa.accept_23_20_6_9_1_2851 43 144 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 144 216 6 7 24 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 144 216 (Polychromatic418967fa.accept_15_11_9_6_1_1321 41 144 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 144 216 8 5 18 27 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 144 216 3 13 48 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 144 216 2 19 72 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 144 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 37 144 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 144 216 36 1 4 6 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 144 216 (Polychromatic418967fa.accept_10_5_4_6_1_319 35 144 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 144 216 2 17 72 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 144 216 3 11 48 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 144 216 8 4 18 27 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 144 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 31 144 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 144 216 6 5 24 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 144 216 (Polychromatic418967fa.accept_15_14_9_6_1_5093 29 144 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 144 216 4 7 36 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 144 216 9 3 16 24 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 144 216 2 13 72 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 144 216
  (Polychromatic418967fa.accept_10_5_4_6_1_319 25 144 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 144 216 24 1 6 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 144 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 23 144 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 144 216 2 11 72 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 144 216 3 7 48 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 144 216 4 5 36 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 144 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 19
  144 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 144 216 18 1 8 12 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 144 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 17 144 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 144 216 8 2 18 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 15 144 216 3 5 48 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 14 144 216 2 7 72 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 144 216 (Polychromatic418967fa.accept_19_13_11_7_1_4451 13 144 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 144 216 12 1 12 18 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 144 216
  (Polychromatic418967fa.accept_13_11_1_8_1_1776 11 144 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 144 216 2 5 72 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 9 144 216 9 1 16 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 8 144 216 8 1 18 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 7 144 216 (Polychromatic418967fa.accept_13_7_1_8_1_1778 7 144 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 144 216 6 1 24 36 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 144 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 5
  144 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 144 216 4 1 36 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 144 216 3 1 48 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 144 216 2 1 72 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 144 216
  (Polychromatic418967fa.accept_15_1_9_6_1_1323 1 144 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 144 216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 74 143 216
  (Eq.refl Bool.true) (allA_succ_of_accept 73 143 216 (accept_3_4 73 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 143 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 72 143 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 143 216 (Polychromatic418967fa.accept_16_7_15_8_1_278 71 143
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 143 216 (accept_3_4 70 143
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 143 216
  (Polychromatic418967fa.accept_10_9_3_6_1_686 69 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 143 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 68 143 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 143 216 (accept_3_4 67 143 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 143 216 (Polychromatic418967fa.accept_14_10_3_6_1_2728 66 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 143 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 65 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 143 216 (accept_3_4 64 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 143 216 (Polychromatic418967fa.accept_25_13_18_16_1_12824 63 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 62 143 216 (Polychromatic418967fa.accept_15_2_8_6_1_1340 62 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 143 216 (accept_3_4 61 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 143 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 60 143 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 143 216
  (Polychromatic418967fa.accept_10_9_3_6_1_686 59 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 143 216 (accept_3_4 58 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 143 216 (Polychromatic418967fa.accept_10_7_3_6_1_644 57 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 143 216 (Polychromatic418967fa.accept_17_5_7_12_1_1951 56 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 143 216 (accept_3_4 55 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 143 216 (Polychromatic418967fa.accept_17_3_7_12_1_2016 54 143
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 143 216
  (Polychromatic418967fa.accept_7_4_3_6_1_340 53 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 143 216 (accept_3_4 52 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 143 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 51 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 143 216 (Polychromatic418967fa.accept_22_6_11_18_1_11255 50 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 143 216 (accept_3_4 49 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 143 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 48 143
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 143 216
  (Polychromatic418967fa.accept_10_7_3_6_1_644 47 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 143 216 (accept_3_4 46 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 143 216 (Polychromatic418967fa.accept_22_1_11_18_1_12823 45 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 44 143 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 44 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 143 216 (accept_3_4 43 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 143 216 (Polychromatic418967fa.accept_23_19_5_9_1_12822 42 143
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 143 216
  (Polychromatic418967fa.accept_16_9_15_8_1_3425 41 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 143 216 (accept_3_4 40 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 143 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 39 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 143 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 38 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 143 216 (accept_3_4 37 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 143 216 (Polychromatic418967fa.accept_16_4_15_8_1_2413 36 143
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 143 216
  (Polychromatic418967fa.accept_19_16_10_7_1_8710 35 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 143 216 (accept_3_4 34 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 143 216 (Polychromatic418967fa.accept_16_1_15_8_1_2411 33 143 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 143 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 32 143 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 143 216 (accept_3_4 31 143 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 143 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 30
  143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 143 216
  (Polychromatic418967fa.accept_10_9_3_6_1_686 29 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 143 216 (accept_3_4 28 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 143 216 (Polychromatic418967fa.accept_10_7_3_6_1_644 27 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 143 216 (Polychromatic418967fa.accept_22_4_11_18_1_1892 26 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 143 216 (accept_3_4 25 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 143 216 (Polychromatic418967fa.accept_14_10_3_6_1_2728 24 143
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 143 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 23 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 143 216 (accept_3_4 22 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 143 216 (Polychromatic418967fa.accept_17_4_7_12_1_6556 21 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 143 216 (Polychromatic418967fa.accept_16_4_15_8_1_2413 20 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 143 216 (accept_3_4 19 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 143 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 18 143 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 143 216
  (Polychromatic418967fa.accept_10_7_3_6_1_644 17 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 143 216 (accept_3_4 16 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 143 216 (Polychromatic418967fa.accept_21_15_17_6_1_6661 15 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 143 216 (Polychromatic418967fa.accept_15_14_8_6_1_2133 14 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 143 216 (accept_3_4 13 143 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 143 216 (Polychromatic418967fa.accept_16_12_15_8_1_4586 12 143
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 143 216
  (Polychromatic418967fa.accept_7_4_3_6_1_340 11 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 143 216 (accept_3_4 10 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  143 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 9 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 143 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 8 143 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 143 216 (accept_3_4 7 143 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 143 216 (Polychromatic418967fa.accept_22_6_11_18_1_11255 6 143 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 143 216
  (Polychromatic418967fa.accept_17_5_7_12_1_1951 5 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 143 216 (accept_3_4 4 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  143 216 (Polychromatic418967fa.accept_17_3_7_12_1_2016 3 143 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 143 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 2 143 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 143 216 (accept_3_4 1 143 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 143 216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 75 142 216 (Eq.refl Bool.true) (allA_succ_of_gcd 74 142 216 2 37 71 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 142 216
  (Polychromatic418967fa.accept_7_3_2_6_1_56 73 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 142 216 2 36 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 142 216 (accept_3_5 71 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 142 216 2 35 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 142 216 (Polychromatic418967fa.accept_11_3_10_7_1_129 69 142 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 142 216 2 34 71 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 142 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 67 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 142 216 2 33 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 142 216 (accept_3_5 65 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 142 216 2 32 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 142 216 (Polychromatic418967fa.accept_30_3_22_6_1_12791 63 142 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 142 216 2 31 71 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 142 216
  (Polychromatic418967fa.accept_10_1_2_6_1_638 61 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 142 216 2 30 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 142 216 (accept_3_5 59 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 142 216 2 29 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 142 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 57 142 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 142 216 2 28 71 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 142 216
  (Polychromatic418967fa.accept_19_17_9_7_1_3171 55 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 142 216 2 27 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 142 216 (accept_3_5 53 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 142 216 2 26 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 142 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 51 142 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 142 216 2 25 71 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 142 216
  (Polychromatic418967fa.accept_13_10_12_8_1_2550 49 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 48 142 216 2 24 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 47 142 216 (accept_3_5 47 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 142 216 2 23 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 142 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 45 142 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 142 216 2 22 71 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 142 216
  (Polychromatic418967fa.accept_7_1_2_6_1_55 43 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 142 216 2 21 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 142 216 (accept_3_5 41 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 142 216 2 20 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 142 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 39 142 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 142 216 2 19 71 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 142 216
  (Polychromatic418967fa.accept_29_8_26_13_1_12821 37 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 36 142 216 2 18 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 35 142 216 (accept_3_5 35 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 142 216 2 17 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 142 216 (Polychromatic418967fa.accept_13_7_12_8_1_199 33 142 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 142 216 2 16 71 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 142 216
  (Polychromatic418967fa.accept_7_3_2_6_1_56 31 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 142 216 2 15 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 142 216 (accept_3_5 29 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 142 216 2 14 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 27 142 216 (Polychromatic418967fa.accept_13_1_12_8_1_1818 27 142 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 142 216 2 13 71 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 142 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 25 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 142 216 2 12 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 142 216 (accept_3_5 23 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 142 216 2 11 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 142 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 21 142 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 142 216 2 10 71 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 142 216
  (Polychromatic418967fa.accept_17_2_6_12_1_7912 19 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 142 216 2 9 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 142 216 (accept_3_5 17 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 142 216 2 8 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 15 142 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 15 142 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 142 216 2 7 71 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 142 216
  (Polychromatic418967fa.accept_15_13_7_6_1_682 13 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 142 216 2 6 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 142 216 (accept_3_5 11 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 142 216 2 5 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 142 216 (Polychromatic418967fa.accept_13_9_12_8_1_570 9 142 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 142 216 2 4 71 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 142 216
  (Polychromatic418967fa.accept_13_7_12_8_1_199 7 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 142 216 2 3 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 142 216 (accept_3_5 5 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 142
  216 2 2 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3
  142 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 3 142 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 2 142 216 2 1 71 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 1 142 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 1 142 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 142
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 76 141 216 (Eq.refl
  Bool.true) (allA_succ_of_gcd 75 141 216 3 25 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 74 141 216 (Polychromatic418967fa.accept_13_9_11_8_1_195 74 141 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 141 216
  (Polychromatic418967fa.accept_19_16_8_7_1_7226 73 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 141 216 3 24 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 141 216 (Polychromatic418967fa.accept_11_5_9_7_1_411 71 141 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 141 216
  (Polychromatic418967fa.accept_26_18_11_8_1_5158 70 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 69 141 216 3 23 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 68 141 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 68 141 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 141 216
  (Polychromatic418967fa.accept_10_7_1_6_1_673 67 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 141 216 3 22 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 141 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 65 141 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 141 216
  (Polychromatic418967fa.accept_21_1_15_6_1_6620 64 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 141 216 3 21 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 141 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 62 141 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 141 216 (Polychromatic418967fa.accept_7_5_1_6_1_163
  61 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 141 216 3 20 47 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 141 216
  (Polychromatic418967fa.accept_16_11_13_8_1_1578 59 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 141 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 58 141 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 141 216 3 19 47 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 141 216
  (Polychromatic418967fa.accept_13_4_11_8_1_1768 56 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 141 216 (Polychromatic418967fa.accept_10_5_1_6_1_672 55 141 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 141 216 3 18 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 141 216 (Polychromatic418967fa.accept_13_1_11_8_1_2562
  53 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 141 216
  (Polychromatic418967fa.accept_10_2_1_6_1_634 52 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 141 216 3 17 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 141 216 (Polychromatic418967fa.accept_19_12_8_7_1_7209 50 141 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 141 216
  (Polychromatic418967fa.accept_11_5_9_7_1_411 49 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 141 216 3 16 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 141 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 47 141 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 141 216 (Polychromatic418967fa.accept_11_2_9_7_1_124
  46 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 141 216 3 15 47 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 141 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 44 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 141 216 (Polychromatic418967fa.accept_13_4_11_8_1_1768 43 141 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 141 216 3 14 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 141 216 (Polychromatic418967fa.accept_17_7_5_12_1_1997
  41 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 141 216
  (Polychromatic418967fa.accept_7_5_1_6_1_163 40 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 141 216 3 13 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 141 216 (Polychromatic418967fa.accept_11_5_9_7_1_411 38 141 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 141 216 (Polychromatic418967fa.accept_7_2_1_6_1_173
  37 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 141 216 3 12 47 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 141 216
  (Polychromatic418967fa.accept_10_5_1_6_1_672 35 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 141 216 (Polychromatic418967fa.accept_19_15_8_7_1_11482 34 141 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 141 216 3 11 47 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 141 216
  (Polychromatic418967fa.accept_10_2_1_6_1_634 32 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 141 216 (Polychromatic418967fa.accept_19_12_8_7_1_7209 31 141 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 141 216 3 10 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 141 216 (Polychromatic418967fa.accept_13_3_11_8_1_1094
  29 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 141 216
  (Polychromatic418967fa.accept_16_12_13_8_1_2409 28 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 27 141 216 3 9 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 26 141 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 26 141 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 141 216
  (Polychromatic418967fa.accept_10_5_1_6_1_672 25 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 141 216 3 8 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 141 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 23 141 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 141 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 22 141
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 141 216 3 7 47 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 141 216
  (Polychromatic418967fa.accept_16_4_13_8_1_3424 20 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 141 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 19 141 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 141 216 3 6 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 141 216 (Polychromatic418967fa.accept_10_7_1_6_1_673
  17 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 141 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 16 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 141 216 3 5 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 141 216 (Polychromatic418967fa.accept_13_1_11_8_1_2562 14 141 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 141 216 (Polychromatic418967fa.accept_11_2_9_7_1_124 13 141
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 141 216 3 4 47 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 141 216
  (Polychromatic418967fa.accept_16_11_13_8_1_1578 11 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 141 216 (Polychromatic418967fa.accept_13_10_11_8_1_1770 10 141 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 141 216 3 3 47 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 141 216
  (Polychromatic418967fa.accept_17_8_5_12_1_7925 8 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 141 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 7 141 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 141 216 3 2 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 141 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 5 141 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 141 216
  (Polychromatic418967fa.accept_13_4_11_8_1_1768 4 141 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 141 216 3 1 47 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 141 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 2 141 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 141 216 (Polychromatic418967fa.accept_13_1_11_8_1_2562 1 141
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 141
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 77 140 216 (Eq.refl
  Bool.true) (allA_succ_of_gcd 76 140 216 4 19 35 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 75 140 216 (Polychromatic418967fa.accept_16_11_12_8_1_1592 75 140 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 140 216 2 37 70 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 140 216 (accept_3_4 73
  140 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 140 216 4 18 35 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 140 216
  (Polychromatic418967fa.accept_15_11_5_6_1_669 71 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 140 216 2 35 70 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 140 216 (Polychromatic418967fa.accept_13_4_10_8_1_1817 69 140 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 140 216 4 17 35 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 140 216 (accept_3_4 67 140 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 140 216 2 33 70 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 140 216
  (Polychromatic418967fa.accept_16_1_12_8_1_2405 65 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 140 216 4 16 35 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 140 216 (Polychromatic418967fa.accept_13_11_10_8_1_1804 63 140 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 140 216 2 31 70 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 140 216 (accept_3_4 61 140 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 140 216 4 15 35 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 140 216
  (Polychromatic418967fa.accept_11_4_8_7_1_819 59 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 140 216 2 29 70 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 140 216 (Polychromatic418967fa.accept_13_5_10_8_1_1127 57 140 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 140 216 4 14 35 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 140 216 (accept_3_4 55 140 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 140 216 2 27 70 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 140 216
  (Polychromatic418967fa.accept_16_5_12_8_1_2521 53 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 140 216 4 13 35 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 140 216 (Polychromatic418967fa.accept_13_12_10_8_1_3343 51 140 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 140 216 2 25 70 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 140 216 (accept_3_4 49 140 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 140 216 4 12 35 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 140 216
  (Polychromatic418967fa.accept_16_15_12_8_1_4585 47 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 46 140 216 2 23 70 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 45 140 216 (Polychromatic418967fa.accept_16_13_12_8_1_2451 45 140 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 140 216 4 11 35 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 140 216 (accept_3_4 43
  140 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 140 216 2 21 70 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 140 216
  (Polychromatic418967fa.accept_13_2_10_8_1_1126 41 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 140 216 4 10 35 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 140 216 (Polychromatic418967fa.accept_16_7_12_8_1_2450 39 140 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 140 216 2 19 70 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 140 216 (accept_3_4 37 140 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 140 216 4 9 35 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 140 216
  (Polychromatic418967fa.accept_16_3_12_8_1_808 35 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 140 216 2 17 70 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 140 216 (Polychromatic418967fa.accept_13_7_10_8_1_567 33 140 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 140 216 4 8 35 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 140 216 (accept_3_4 31 140 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 140 216 2 15 70 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 140 216
  (Polychromatic418967fa.accept_15_14_5_6_1_6168 29 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 140 216 4 7 35 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 140 216 (Polychromatic418967fa.accept_15_12_5_6_1_2148 27 140 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 140 216 2 13 70 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 140 216 (accept_3_4 25 140 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 24 140 216 4 6 35 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 140 216 (Polychromatic418967fa.accept_16_7_12_8_1_2450 23 140
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 140 216 2 11 70 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 140 216
  (Polychromatic418967fa.accept_16_5_12_8_1_2521 21 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 140 216 4 5 35 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 140 216 (accept_3_4 19 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18
  140 216 2 9 70 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 140 216 (Polychromatic418967fa.accept_13_4_10_8_1_1817 17 140 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 140 216 4 4 35 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 140 216 (Polychromatic418967fa.accept_11_4_8_7_1_819
  15 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 140 216 2 7 70 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 140 216
  (accept_3_4 13 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 140 216 4 3 35 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 140 216
  (Polychromatic418967fa.accept_13_11_10_8_1_1804 11 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 10 140 216 2 5 70 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 9 140 216 (Polychromatic418967fa.accept_16_9_12_8_1_1554 9 140 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 140 216 4 2 35 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 140 216 (accept_3_4 7 140 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 140 216 2 3 70 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 140 216 (Polychromatic418967fa.accept_13_5_10_8_1_1127
  5 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 140 216 4 1 35 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 140 216
  (Polychromatic418967fa.accept_15_3_5_6_1_4005 3 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 140 216 2 1 70 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 140 216 (accept_3_4 1 140 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 140
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 78 139 216 (Eq.refl
  Bool.true) (allA_succ_of_accept 77 139 216 (accept_3_5 77 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 139 216 (Polychromatic418967fa.accept_13_11_9_8_1_1125 76 139 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 139 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 75 139
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 139 216 (accept_3_5 74 139
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 139 216
  (Polychromatic418967fa.accept_10_3_9_6_1_94 73 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 139 216 (Polychromatic418967fa.accept_13_7_9_8_1_188 72 139 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 139 216 (accept_3_5 71 139 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 139 216 (Polychromatic418967fa.accept_15_10_4_6_1_2129 70 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 139 216
  (Polychromatic418967fa.accept_13_4_9_8_1_1736 69 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 139 216 (accept_3_5 68 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 139 216 (Polychromatic418967fa.accept_16_3_11_8_1_830 67 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 139 216 (Polychromatic418967fa.accept_13_1_9_8_1_1734 66 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 139 216 (accept_3_5 65 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 139 216 (Polychromatic418967fa.accept_13_12_9_8_1_2595 64 139
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 139 216
  (Polychromatic418967fa.accept_10_3_9_6_1_94 63 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 139 216 (accept_3_5 62 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 139 216 (Polychromatic418967fa.accept_14_5_13_6_1_3574 61 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 139 216 (Polychromatic418967fa.accept_16_12_11_8_1_832 60 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 139 216 (accept_3_5 59 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 139 216 (Polychromatic418967fa.accept_15_13_4_6_1_3046 58 139
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 139 216
  (Polychromatic418967fa.accept_20_17_19_16_1_6996 57 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 139 216 (accept_3_5 56 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 139 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 55 139 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 139 216 (Polychromatic418967fa.accept_14_12_13_6_1_1140 54 139
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 139 216 (accept_3_5 53 139
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 139 216
  (Polychromatic418967fa.accept_16_4_11_8_1_1574 52 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 139 216 (Polychromatic418967fa.accept_13_12_9_8_1_2595 51 139 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 139 216 (accept_3_5 50 139 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 139 216 (Polychromatic418967fa.accept_14_7_13_6_1_1177 49 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 139 216
  (Polychromatic418967fa.accept_23_2_1_9_1_12820 48 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 139 216 (accept_3_5 47 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 139 216 (Polychromatic418967fa.accept_13_7_9_8_1_188 46 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 139 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 45 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 139 216 (accept_3_5 44 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 139 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 43 139 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 139 216
  (Polychromatic418967fa.accept_13_3_9_8_1_4202 42 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 139 216 (accept_3_5 41 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 139 216 (Polychromatic418967fa.accept_13_1_9_8_1_1734 40 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 139 216 (Polychromatic418967fa.accept_15_9_4_6_1_3075 39 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 139 216 (accept_3_5 38 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 139 216 (Polychromatic418967fa.accept_13_11_9_8_1_1125 37 139
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 139 216
  (Polychromatic418967fa.accept_16_4_11_8_1_1574 36 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 139 216 (accept_3_5 35 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 139 216 (Polychromatic418967fa.accept_22_12_7_18_1_9723 34 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 139 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 33 139 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 139 216 (accept_3_5 32 139 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 139 216 (Polychromatic418967fa.accept_23_8_1_9_1_12819 31 139 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 139 216
  (Polychromatic418967fa.accept_13_4_9_8_1_1736 30 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 139 216 (accept_3_5 29 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 139 216 (Polychromatic418967fa.accept_15_13_4_6_1_3046 28 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 139 216 (Polychromatic418967fa.accept_13_1_9_8_1_1734 27 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 139 216 (accept_3_5 26 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 139 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 25 139
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 139 216
  (Polychromatic418967fa.accept_13_11_9_8_1_1125 24 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 139 216 (accept_3_5 23 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 139 216 (Polychromatic418967fa.accept_19_3_6_7_1_10044 22 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 139 216 (Polychromatic418967fa.accept_14_7_13_6_1_1177 21 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 139 216 (accept_3_5 20 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 139 216 (Polychromatic418967fa.accept_14_5_13_6_1_3574 19 139
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 139 216
  (Polychromatic418967fa.accept_19_18_6_7_1_5882 18 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 139 216 (accept_3_5 17 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 139 216 (Polychromatic418967fa.accept_13_3_9_8_1_4202 16 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 139 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 15 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 139 216 (accept_3_5 14 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 139 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 13 139 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 139 216
  (Polychromatic418967fa.accept_13_12_9_8_1_2595 12 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 139 216 (accept_3_5 11 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 139 216 (Polychromatic418967fa.accept_15_10_4_6_1_2129 10 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 139 216 (Polychromatic418967fa.accept_15_9_4_6_1_3075 9 139 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 139 216 (accept_3_5 8 139 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 139 216 (Polychromatic418967fa.accept_13_7_9_8_1_188 7 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 139 216
  (Polychromatic418967fa.accept_22_6_7_18_1_9725 6 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 139 216 (accept_3_5 5 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  139 216 (Polychromatic418967fa.accept_13_4_9_8_1_1736 4 139 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 139 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 3 139 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 139 216 (accept_3_5 2 139 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 139 216 (Polychromatic418967fa.accept_13_1_9_8_1_1734 1 139 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 139
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 79 138 216 (Eq.refl
  Bool.true) (allA_succ_of_gcd 78 138 216 6 13 23 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 77 138 216 (Polychromatic418967fa.accept_21_14_12_6_1_8222 77 138 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 138 216 2 38 69 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 138 216 3 25 46 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 138 216 2 37 69
  108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 138 216
  (Polychromatic418967fa.accept_10_3_8_6_1_326 73 138 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 138 216 6 12 23 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 138 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 71 138 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 138 216 2 35 69 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 138 216 3 23 46 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 138 216 2 34 69 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 138 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 67 138 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 138 216 6 11 23 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 138 216 (Polychromatic418967fa.accept_15_5_3_6_1_2128 65 138 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 138 216 2 32 69 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 138 216 3 21 46 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 138 216 2 31 69 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 138 216
  (Polychromatic418967fa.accept_15_1_3_6_1_621 61 138 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 138 216 6 10 23 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 138 216 (Polychromatic418967fa.accept_19_2_5_7_1_10021 59 138 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 138 216 2 29 69 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 138 216 3 19 46 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 138 216 2 28 69 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 138 216
  (Polychromatic418967fa.accept_14_13_12_6_1_2735 55 138 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 54 138 216 6 9 23 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 53 138 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 53 138 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 138 216 2 26 69 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 138 216 3 17 46 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 138 216 2 25 69 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 138 216
  (Polychromatic418967fa.accept_21_7_12_6_1_3624 49 138 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 138 216 6 8 23 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 138 216 (Polychromatic418967fa.accept_19_9_5_7_1_5853 47 138 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 138 216 2 23 69 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 138 216 3 15 46 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 138 216 2 22 69 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 138 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 43 138 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 138 216 6 7 23 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 138 216 (Polychromatic418967fa.accept_14_13_12_6_1_2735 41 138 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 138 216 2 20 69 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 138 216 3 13 46 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 138 216 2 19 69 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 138 216
  (Polychromatic418967fa.accept_21_16_12_6_1_8274 37 138 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 36 138 216 6 6 23 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 35 138 216 (Polychromatic418967fa.accept_15_5_3_6_1_2128 35 138 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 138 216 2 17 69 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 138 216 3 11 46 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 138 216 2 16 69 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 138 216
  (Polychromatic418967fa.accept_15_1_3_6_1_621 31 138 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 138 216 6 5 23 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 138 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 29 138 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 138 216 2 14 69 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 138 216 3 9 46 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 138 216 2 13 69 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 138 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 25 138 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 138 216 6 4 23 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 138 216 (Polychromatic418967fa.accept_10_3_8_6_1_326 23 138 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 138 216 2 11 69 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 138 216 3 7 46 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 138 216 2 10 69 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 138 216
  (Polychromatic418967fa.accept_21_19_12_6_1_6689 19 138 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 18 138 216 6 3 23 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 17 138 216 (Polychromatic418967fa.accept_19_17_5_7_1_5896 17 138 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 138 216 2 8 69 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 138 216 3 5 46 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 138 216 2 7 69 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 138 216
  (Polychromatic418967fa.accept_10_3_8_6_1_326 13 138 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 138 216 6 2 23 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 138 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 11 138 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 138 216 2 5 69 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 138 216 3 3 46 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 138 216 2 4 69 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 138 216 (Polychromatic418967fa.accept_17_7_2_12_1_1069
  7 138 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 138 216 6 1 23 36 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 138 216
  (Polychromatic418967fa.accept_15_5_3_6_1_2128 5 138 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 4 138 216 2 2 69 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 3 138 216 3 1 46 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 2 138 216 2 1 69 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 138 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 1 138 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 138
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 80 137 216 (Eq.refl
  Bool.true) (allA_succ_of_accept 79 137 216 (accept_3_4 79 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 137 216 (Polychromatic418967fa.accept_19_2_4_7_1_10048 78 137 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 137 216 (Polychromatic418967fa.accept_13_12_7_8_1_1104 77 137
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 137 216 (accept_3_4 76 137
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 137 216
  (Polychromatic418967fa.accept_7_5_4_6_1_167 75 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 137 216 (Polychromatic418967fa.accept_13_9_7_8_1_1122 74 137 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 137 216 (accept_3_4 73 137 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 137 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 72 137 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 137 216 (Polychromatic418967fa.accept_10_1_7_6_1_91
  71 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 137 216 (accept_3_4 70
  137 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 137 216
  (Polychromatic418967fa.accept_19_12_4_7_1_4459 69 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 137 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 68 137 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 137 216 (accept_3_4 67 137 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 137 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 66 137 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 137 216 (Polychromatic418967fa.accept_7_2_4_6_1_166
  65 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 137 216 (accept_3_4 64
  137 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 137 216
  (Polychromatic418967fa.accept_10_3_7_6_1_659 63 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 137 216 (Polychromatic418967fa.accept_13_10_7_8_1_1794 62 137 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 137 216 (accept_3_4 61 137 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 137 216 (Polychromatic418967fa.accept_16_12_9_8_1_2508 60 137 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 137 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 59 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 137 216 (accept_3_4 58 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 137 216 (Polychromatic418967fa.accept_15_12_2_6_1_2127 57 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 137 216 (Polychromatic418967fa.accept_15_11_2_6_1_3010 56 137 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 137 216 (accept_3_4 55 137 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 137 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 54 137 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 137 216
  (Polychromatic418967fa.accept_10_3_7_6_1_659 53 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 137 216 (accept_3_4 52 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 137 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 51 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 137 216 (Polychromatic418967fa.accept_17_16_1_12_1_6584 50 137 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 137 216 (accept_3_4 49 137 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 137 216 (Polychromatic418967fa.accept_13_9_7_8_1_1122 48 137
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 137 216
  (Polychromatic418967fa.accept_7_5_4_6_1_167 47 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 137 216 (accept_3_4 46 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 137 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 45 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 137 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 44 137 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 137 216 (accept_3_4 43 137 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 137 216 (Polychromatic418967fa.accept_11_9_5_7_1_815 42 137 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 137 216
  (Polychromatic418967fa.accept_10_1_7_6_1_91 41 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 137 216 (accept_3_4 40 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 137 216 (Polychromatic418967fa.accept_16_7_9_8_1_829 39 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 137 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 38 137 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 137 216 (accept_3_4 37 137 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 137 216 (Polychromatic418967fa.accept_13_10_7_8_1_1794 36 137 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 137 216
  (Polychromatic418967fa.accept_13_9_7_8_1_1122 35 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 137 216 (accept_3_4 34 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 137 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 33 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 137 216 (Polychromatic418967fa.accept_17_15_1_12_1_7910 32 137 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 137 216 (accept_3_4 31 137 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 137 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 30 137 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 137 216
  (Polychromatic418967fa.accept_13_3_7_8_1_4192 29 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 137 216 (accept_3_4 28 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 137 216 (Polychromatic418967fa.accept_13_1_7_8_1_1796 27 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 137 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 26 137 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 137 216 (accept_3_4 25 137 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 137 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 24 137 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 137 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 23 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 137 216 (accept_3_4 22 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 137 216 (Polychromatic418967fa.accept_10_1_7_6_1_91 21 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 137 216 (Polychromatic418967fa.accept_11_9_5_7_1_815 20 137 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 137 216 (accept_3_4 19 137 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 137 216 (Polychromatic418967fa.accept_21_18_11_6_1_8245 18 137
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 137 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 17 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 137 216 (accept_3_4 16 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 137 216 (Polychromatic418967fa.accept_13_2_7_8_1_4221 15 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 137 216 (Polychromatic418967fa.accept_13_1_7_8_1_1796 14 137 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 137 216 (accept_3_4 13 137 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 137 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 12 137 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 137 216
  (Polychromatic418967fa.accept_10_1_7_6_1_91 11 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 137 216 (accept_3_4 10 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  137 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 9 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 137 216 (Polychromatic418967fa.accept_15_8_2_6_1_2125 8 137 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 137 216 (accept_3_4 7 137 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 137 216 (Polychromatic418967fa.accept_17_6_1_12_1_4115 6 137 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 137 216
  (Polychromatic418967fa.accept_7_5_4_6_1_167 5 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 137 216 (accept_3_4 4 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  137 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 3 137 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 137 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 2 137 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 137 216 (accept_3_4 1 137 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 137 216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 81 136 216 (Eq.refl Bool.true) (allA_succ_of_gcd 80 136 216 8 10 17 27 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 136 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 79 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 136 216 2 39 68 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 136 216 (accept_3_5 77 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 136 216 4 19 34 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 136 216 (Polychromatic418967fa.accept_21_12_10_6_1_1191 75 136 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 136 216 2 37 68 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 136 216
  (Polychromatic418967fa.accept_14_3_10_6_1_1136 73 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 136 216 8 9 17 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 136 216 (accept_3_5 71 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70
  136 216 2 35 68 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 69 136 216 (Polychromatic418967fa.accept_11_3_4_7_1_114 69 136 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 136 216 4 17 34 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 136 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 67
  136 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 136 216 2 33 68 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 136 216 (accept_3_5 65
  136 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 136 216 8 8 17 27 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 136 216
  (Polychromatic418967fa.accept_11_8_4_7_1_1303 63 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 136 216 2 31 68 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 136 216 (Polychromatic418967fa.accept_19_4_3_7_1_5876 61 136 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 136 216 4 15 34 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 136 216 (accept_3_5 59 136 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 136 216 2 29 68 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 136 216
  (Polychromatic418967fa.accept_21_15_10_6_1_11306 57 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 56 136 216 8 7 17 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 55 136 216 (Polychromatic418967fa.accept_15_10_1_6_1_3033 55 136 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 136 216 2 27 68 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 136 216 (accept_3_5 53 136 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 136 216 4 13 34 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 136 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 51 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 136 216 2 25 68 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 136 216 (Polychromatic418967fa.accept_22_5_4_18_1_12818 49 136 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 136 216 8 6 17 27 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 136 216 (accept_3_5 47 136 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 136 216 2 23 68 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 136 216
  (Polychromatic418967fa.accept_14_3_10_6_1_1136 45 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 136 216 4 11 34 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 136 216 (Polychromatic418967fa.accept_19_5_3_7_1_10042 43 136 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 136 216 2 21 68 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 136 216 (accept_3_5 41 136 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 136 216 8 5 17 27 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 136 216
  (Polychromatic418967fa.accept_7_4_3_6_1_340 39 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 136 216 2 19 68 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 136 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 37 136 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 136 216 4 9 34 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 136 216 (accept_3_5 35 136 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 136 216 2 17 68 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 136 216 (Polychromatic418967fa.accept_15_3_1_6_1_206
  33 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 136 216 8 4 17 27
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 136 216
  (Polychromatic418967fa.accept_14_3_10_6_1_1136 31 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 136 216 2 15 68 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 136 216 (accept_3_5 29 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 136 216 4 7 34 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 136 216 (Polychromatic418967fa.accept_13_1_6_8_1_208 27 136 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 136 216 2 13 68 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 136 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 25
  136 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 136 216 8 3 17 27 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 136 216 (accept_3_5 23
  136 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 136 216 2 11 68 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 136 216
  (Polychromatic418967fa.accept_26_21_6_8_1_12817 21 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 20 136 216 4 5 34 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 19 136 216 (Polychromatic418967fa.accept_11_8_4_7_1_1303 19 136 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 136 216 2 9 68 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 136 216 (accept_3_5 17 136 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 136 216 8 2 17 27 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 136 216
  (Polychromatic418967fa.accept_13_2_6_8_1_1092 15 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 136 216 2 7 68 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 136 216 (Polychromatic418967fa.accept_19_13_3_7_1_4423 13 136 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 136 216 4 3 34 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 136 216 (accept_3_5 11 136 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 136 216 2 5 68 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 136 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 9 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 136 216 8 1 17 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 136 216 (Polychromatic418967fa.accept_15_7_1_6_1_6150 7 136 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 136 216 2 3 68 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 136 216 (accept_3_5 5 136 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 4 136 216 4 1 34 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 136 216 (Polychromatic418967fa.accept_11_3_4_7_1_114 3 136 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 136 216 2 1 68 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 136 216
  (Polychromatic418967fa.accept_13_1_6_8_1_208 1 136 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 136 216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 82 135
  216 (Eq.refl Bool.true) (allA_succ_of_gcd 81 135 216 27 3 5 8 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 135 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 80 135 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 135 216
  (Polychromatic418967fa.accept_10_9_5_6_1_691 79 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 135 216 3 26 45 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 135 216 (Polychromatic418967fa.accept_13_12_5_8_1_1101 77 135 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 135 216
  (Polychromatic418967fa.accept_11_10_3_7_1_2564 76 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 135 216 3 25 45 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 135 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 74 135 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 135 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 73
  135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 135 216 9 8 15 24 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 135 216
  (Polychromatic418967fa.accept_7_1_2_6_1_55 71 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 135 216 (Polychromatic418967fa.accept_11_4_3_7_1_828 70 135 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 135 216 3 23 45 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 135 216 (Polychromatic418967fa.accept_13_3_5_8_1_1099
  68 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 135 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 67 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 135 216 3 22 45 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 135 216 (Polychromatic418967fa.accept_11_10_3_7_1_2564 65 135 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 135 216
  (Polychromatic418967fa.accept_7_1_2_6_1_55 64 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 135 216 9 7 15 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 135 216 (Polychromatic418967fa.accept_13_10_5_8_1_2555 62 135 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 135 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 61 135
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 135 216 3 20 45 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 135 216
  (Polychromatic418967fa.accept_7_3_2_6_1_56 59 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 135 216 (Polychromatic418967fa.accept_19_1_2_7_1_2054 58 135 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 135 216 3 19 45 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 135 216
  (Polychromatic418967fa.accept_21_14_9_6_1_11289 56 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 135 216 (Polychromatic418967fa.accept_13_3_5_8_1_1099 55 135 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 135 216 27 2 5 8 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 135 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 53 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 135 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 52 135 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 135 216 3 17 45 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 135 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 50
  135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 135 216
  (Polychromatic418967fa.accept_10_9_5_6_1_691 49 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 135 216 3 16 45 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 135 216 (Polychromatic418967fa.accept_16_15_7_8_1_8189 47 135 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 135 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 46 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 135 216 9 5 15 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 135 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 44 135 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 135 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 43 135 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 135 216 3 14 45 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 135 216
  (Polychromatic418967fa.accept_10_1_5_6_1_649 41 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 135 216 (Polychromatic418967fa.accept_13_1_5_8_1_207 40 135 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 135 216 3 13 45 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 135 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 38
  135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 135 216
  (Polychromatic418967fa.accept_11_4_3_7_1_828 37 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 135 216 9 4 15 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 135 216 (Polychromatic418967fa.accept_17_1_16_12_1_5298 35 135 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 135 216 (Polychromatic418967fa.accept_10_4_5_6_1_651
  34 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 135 216 3 11 45 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 135 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 32 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 135 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 31 135 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 135 216 3 10 45 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 135 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 29
  135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 135 216
  (Polychromatic418967fa.accept_16_12_7_8_1_1589 28 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 135 216 27 1 5 8 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 135 216 (Polychromatic418967fa.accept_11_4_3_7_1_828 26 135 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 135 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 25 135 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 135 216 3 8 45 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 135 216
  (Polychromatic418967fa.accept_13_10_5_8_1_2555 23 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 135 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 22 135 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 135 216 3 7 45 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 135 216 (Polychromatic418967fa.accept_16_4_7_8_1_5753
  20 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 135 216
  (Polychromatic418967fa.accept_10_9_5_6_1_691 19 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 135 216 9 2 15 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 135 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 17 135 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 135 216 (Polychromatic418967fa.accept_13_3_5_8_1_1099 16 135
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 135 216 3 5 45 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 135 216
  (Polychromatic418967fa.accept_10_4_5_6_1_651 14 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 135 216 (Polychromatic418967fa.accept_17_13_16_12_1_6562 13 135 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 135 216 3 4 45 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 135 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 11 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 135 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 10 135 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 135 216 9 1 15 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 135 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 8 135 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 135 216
  (Polychromatic418967fa.accept_21_7_9_6_1_8212 7 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 135 216 3 2 45 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 135 216 (Polychromatic418967fa.accept_19_5_2_7_1_1019 5 135 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 135 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 4 135 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 135 216 3 1 45 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 135 216
  (Polychromatic418967fa.accept_21_2_9_6_1_9809 2 135 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 135 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 1 135 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 135
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 83 134 216 (Eq.refl
  Bool.true) (allA_succ_of_gcd 82 134 216 2 41 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 81 134 216 (Polychromatic418967fa.accept_25_6_9_16_1_12731 81 134 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 134 216 2 40 67 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 134 216 (accept_3_4 79
  134 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 134 216 2 39 67 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 134 216
  (Polychromatic418967fa.accept_13_12_4_8_1_1120 77 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 134 216 2 38 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 134 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 75 134 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 134 216 2 37 67 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 134 216 (accept_3_4 73 134 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 134 216 2 36 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 134 216
  (Polychromatic418967fa.accept_17_3_15_12_1_5353 71 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 70 134 216 2 35 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 69 134 216 (Polychromatic418967fa.accept_15_9_14_6_1_3004 69 134 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 134 216 2 34 67 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 134 216 (accept_3_4 67 134 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 134 216 2 33 67 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 134 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 65 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 134 216 2 32 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 134 216 (Polychromatic418967fa.accept_13_11_4_8_1_1098 63 134 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 134 216 2 31 67 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 134 216 (accept_3_4 61 134 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 134 216 2 30 67 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 134 216
  (Polychromatic418967fa.accept_19_2_1_7_1_8683 59 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 134 216 2 29 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 134 216 (Polychromatic418967fa.accept_21_15_8_6_1_5106 57 134 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 134 216 2 28 67 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 134 216 (accept_3_4 55 134 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 134 216 2 27 67 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 134 216
  (Polychromatic418967fa.accept_11_9_2_7_1_1298 53 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 134 216 2 26 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 134 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 51 134 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 134 216 2 25 67 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 134 216 (accept_3_4 49 134 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 134 216 2 24 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 134 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 47
  134 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 134 216 2 23 67 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 134 216
  (Polychromatic418967fa.accept_10_5_4_6_1_319 45 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 134 216 2 22 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 134 216 (accept_3_4 43 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 134 216 2 21 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 134 216 (Polychromatic418967fa.accept_32_9_6_24_1_12816 41 134 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 134 216 2 20 67 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 134 216
  (Polychromatic418967fa.accept_15_9_14_6_1_3004 39 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 134 216 2 19 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 134 216 (accept_3_4 37 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 134 216 2 18 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 134 216 (Polychromatic418967fa.accept_10_5_4_6_1_319 35 134 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 134 216 2 17 67 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 134 216
  (Polychromatic418967fa.accept_7_5_1_6_1_163 33 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 134 216 2 16 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 134 216 (accept_3_4 31 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 134 216 2 15 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 134 216 (Polychromatic418967fa.accept_19_10_1_7_1_10040 29 134 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 134 216 2 14 67 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 134 216
  (Polychromatic418967fa.accept_19_8_1_7_1_12815 27 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 134 216 2 13 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 134 216 (accept_3_4 25 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 134 216 2 12 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 134 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 23 134 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 134 216 2 11 67 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 134 216
  (Polychromatic418967fa.accept_14_7_8_6_1_1164 21 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 134 216 2 10 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 134 216 (accept_3_4 19 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 134 216 2 9 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 134 216 (Polychromatic418967fa.accept_26_17_4_8_1_12814 17 134 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 134 216 2 8 67 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 134 216
  (Polychromatic418967fa.accept_10_5_4_6_1_319 15 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 134 216 2 7 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 134 216 (accept_3_4 13 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 134 216 2 6 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 134 216 (Polychromatic418967fa.accept_13_11_4_8_1_1098 11 134 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 134 216 2 5 67 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 134 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 9 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 134 216 2 4 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 134 216 (accept_3_4 7 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 134
  216 2 3 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  134 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 5 134 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 134 216 2 2 67 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 134 216 (Polychromatic418967fa.accept_17_3_15_12_1_5353 3 134 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 134 216 2 1 67 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 134 216 (accept_3_4 1 134 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 134
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 84 133 216 (Eq.refl
  Bool.true) (allA_succ_of_accept 83 133 216 (accept_3_5 83 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 133 216 (Polychromatic418967fa.accept_15_7_13_6_1_696 82 133 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 133 216 (Polychromatic418967fa.accept_21_18_7_6_1_3609 81 133
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 133 216 (accept_3_5 80 133
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 133 216
  (Polychromatic418967fa.accept_10_9_3_6_1_686 79 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 133 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 78 133 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 133 216 (accept_3_5 77 133 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 133 216 (Polychromatic418967fa.accept_13_11_3_8_1_1786 76 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 133 216
  (Polychromatic418967fa.accept_16_11_5_8_1_2427 75 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 133 216 (accept_3_5 74 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 133 216 (Polychromatic418967fa.accept_22_7_1_18_1_12756 73 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 133 216 (Polychromatic418967fa.accept_11_6_1_7_1_1315 72 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 133 216 (accept_3_5 71 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 133 216 (Polychromatic418967fa.accept_13_5_3_8_1_1117 70 133
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 133 216
  (Polychromatic418967fa.accept_10_9_3_6_1_686 69 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 133 216 (accept_3_5 68 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 133 216 (Polychromatic418967fa.accept_10_7_3_6_1_644 67 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 133 216 (Polychromatic418967fa.accept_17_15_14_12_1_1973 66 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 133 216 (accept_3_5 65 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 133 216 (Polychromatic418967fa.accept_14_8_7_6_1_1159 64 133
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 133 216
  (Polychromatic418967fa.accept_13_11_3_8_1_1786 63 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 133 216 (accept_3_5 62 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 133 216 (Polychromatic418967fa.accept_11_6_1_7_1_1315 61 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 133 216 (Polychromatic418967fa.accept_16_12_5_8_1_2492 60 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 133 216 (accept_3_5 59 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 133 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 58 133
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 133 216
  (Polychromatic418967fa.accept_10_7_3_6_1_644 57 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 133 216 (accept_3_5 56 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 133 216 (Polychromatic418967fa.accept_14_13_7_6_1_3525 55 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 133 216 (Polychromatic418967fa.accept_21_12_7_6_1_3607 54 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 133 216 (accept_3_5 53 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 133 216 (Polychromatic418967fa.accept_15_7_13_6_1_696 52 133
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 133 216
  (Polychromatic418967fa.accept_16_3_5_8_1_4543 51 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 133 216 (accept_3_5 50 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 133 216 (Polychromatic418967fa.accept_10_9_3_6_1_686 49 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 133 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 48 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 133 216 (accept_3_5 47 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 133 216 (Polychromatic418967fa.accept_13_7_3_8_1_1750 46 133
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 133 216
  (Polychromatic418967fa.accept_16_13_5_8_1_5814 45 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 133 216 (accept_3_5 44 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 133 216 (Polychromatic418967fa.accept_14_1_7_6_1_3604 43 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 133 216 (Polychromatic418967fa.accept_22_20_1_18_1_12757 42 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 133 216 (accept_3_5 41 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 133 216 (Polychromatic418967fa.accept_23_17_18_9_1_12813 40
  133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 133 216
  (Polychromatic418967fa.accept_10_9_3_6_1_686 39 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 133 216 (accept_3_5 38 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 133 216 (Polychromatic418967fa.accept_10_7_3_6_1_644 37 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 133 216 (Polychromatic418967fa.accept_14_8_7_6_1_1159 36 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 133 216 (accept_3_5 35 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 133 216 (Polychromatic418967fa.accept_15_4_13_6_1_642 34 133
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 133 216
  (Polychromatic418967fa.accept_13_7_3_8_1_1750 33 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 133 216 (accept_3_5 32 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 133 216 (Polychromatic418967fa.accept_13_5_3_8_1_1117 31 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 133 216 (Polychromatic418967fa.accept_21_9_7_6_1_8298 30 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 133 216 (accept_3_5 29 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 133 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 28 133
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 133 216
  (Polychromatic418967fa.accept_10_7_3_6_1_644 27 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 133 216 (accept_3_5 26 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 133 216 (Polychromatic418967fa.accept_21_4_7_6_1_3605 25 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 133 216 (Polychromatic418967fa.accept_13_11_3_8_1_1786 24 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 133 216 (accept_3_5 23 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 133 216 (Polychromatic418967fa.accept_13_9_3_8_1_573 22 133
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 133 216
  (Polychromatic418967fa.accept_25_21_8_16_1_12812 21 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 133 216 (accept_3_5 20 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 133 216 (Polychromatic418967fa.accept_10_9_3_6_1_686 19 133 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 133 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 18 133
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 133 216 (accept_3_5 17 133
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 133 216
  (Polychromatic418967fa.accept_21_16_7_6_1_6687 16 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 133 216 (Polychromatic418967fa.accept_14_1_7_6_1_3604 15 133 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 133 216 (accept_3_5 14 133 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 133 216 (Polychromatic418967fa.accept_14_13_7_6_1_3525 13 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 133 216
  (Polychromatic418967fa.accept_16_12_5_8_1_2492 12 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 133 216 (accept_3_5 11 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 133 216 (Polychromatic418967fa.accept_23_10_18_9_1_12811 10 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 133 216 (Polychromatic418967fa.accept_10_9_3_6_1_686 9 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 133 216 (accept_3_5 8 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 133 216 (Polychromatic418967fa.accept_10_7_3_6_1_644 7 133 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 133 216
  (Polychromatic418967fa.accept_11_6_1_7_1_1315 6 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 133 216 (accept_3_5 5 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  133 216 (Polychromatic418967fa.accept_15_4_13_6_1_642 4 133 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 133 216 (Polychromatic418967fa.accept_16_3_5_8_1_4543 3 133 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 133 216 (accept_3_5 2 133 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 133 216 (Polychromatic418967fa.accept_14_1_7_6_1_3604 1 133 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 133
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 85 132 216
  (Eq.refl Bool.true) (allA_succ_of_gcd 84 132 216 12 7 11 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 132 216 (Polychromatic418967fa.accept_16_3_4_8_1_3450 83 132
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 132 216 2 41 66 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 132 216 3 27 44 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 132 216 4 20 33
  54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 132 216
  (Polychromatic418967fa.accept_16_15_4_8_1_1562 79 132 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 132 216 6 13 22 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 132 216 (Polychromatic418967fa.accept_15_2_12_6_1_3063 77 132 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 132 216 4 19 33 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 132 216 3 25 44 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 132 216 2 37 66 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 132 216
  (Polychromatic418967fa.accept_16_9_4_8_1_2533 73 132 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 132 216 12 6 11 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 132 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 71 132 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 132 216 2 35 66 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 132 216 3 23 44 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 132 216 4 17 33 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 132 216
  (Polychromatic418967fa.accept_15_7_12_6_1_1327 67 132 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 132 216 6 11 22 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 132 216 (Polychromatic418967fa.accept_15_5_12_6_1_639 65 132 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 132 216 4 16 33 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 132 216 3 21 44 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 132 216 2 31 66 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 132 216
  (Polychromatic418967fa.accept_10_1_2_6_1_638 61 132 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 132 216 12 5 11 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 132 216 (Polychromatic418967fa.accept_13_7_2_8_1_1746 59 132 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 132 216 2 29 66 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 132 216 3 19 44 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 132 216 4 14 33 54
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 132 216
  (Polychromatic418967fa.accept_15_10_12_6_1_3000 55 132 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 54 132 216 6 9 22 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 53 132 216 (Polychromatic418967fa.accept_16_5_4_8_1_1560 53 132 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 132 216 4 13 33 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 132 216 3 17 44 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 132 216 2 25 66 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 132 216
  (Polychromatic418967fa.accept_13_10_2_8_1_2603 49 132 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 132 216 12 4 11 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 132 216 (Polychromatic418967fa.accept_15_2_12_6_1_3063 47 132 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 132 216 2 23 66 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 132 216 3 15 44 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 132 216 4 11 33 54
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 132 216
  (Polychromatic418967fa.accept_16_11_4_8_1_3435 43 132 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 132 216 6 7 22 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 132 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 41 132 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 132 216 4 10 33 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 132 216 3 13 44 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 132 216 2 19 66 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 132 216
  (Polychromatic418967fa.accept_15_7_12_6_1_1327 37 132 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 132 216 12 3 11 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 132 216 (Polychromatic418967fa.accept_15_5_12_6_1_639 35 132 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 132 216 2 17 66 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 132 216 3 11 44 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 132 216 4 8 33 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 132 216
  (Polychromatic418967fa.accept_10_1_2_6_1_638 31 132 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 132 216 6 5 22 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 132 216 (Polychromatic418967fa.accept_16_13_4_8_1_4557 29 132 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 132 216 4 7 33 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 132 216 3 9 44 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 132 216 2 13 66 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 132 216
  (Polychromatic418967fa.accept_15_10_12_6_1_3000 25 132 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 24 132 216 12 2 11 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 23 132 216 (Polychromatic418967fa.accept_13_10_2_8_1_2603 23 132 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 132 216 2 11 66 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 132 216 3 7 44 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 132 216 4 5 33 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 132 216
  (Polychromatic418967fa.accept_13_6_2_8_1_1782 19 132 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 132 216 6 3 22 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 132 216 (Polychromatic418967fa.accept_15_2_12_6_1_3063 17 132 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 132 216 4 4 33 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 132 216 3 5 44 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 132 216 2 7 66 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 132 216
  (Polychromatic418967fa.accept_16_13_4_8_1_4557 13 132 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 132 216 12 1 11 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 132 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 11 132 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 132 216 2 5 66 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 132 216 3 3 44 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 132 216 4 2 33 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 132 216
  (Polychromatic418967fa.accept_13_7_2_8_1_1746 7 132 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 132 216 6 1 22 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 132 216 (Polychromatic418967fa.accept_15_5_12_6_1_639 5 132 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 132 216 4 1 33 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 132 216 3 1 44 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 132 216 2 1 66 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 132 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 1 132 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 132
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 86 131 216
  (Eq.refl Bool.true) (allA_succ_of_accept 85 131 216 (accept_3_4 85 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 131 216 (Polychromatic418967fa.accept_13_6_1_8_1_1116 84 131 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 131 216 (Polychromatic418967fa.accept_13_5_1_8_1_1115 83 131
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 131 216 (accept_3_4 82 131
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 131 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 81 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 131 216 (Polychromatic418967fa.accept_11_3_10_7_1_129 80 131 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 131 216 (accept_3_4 79 131 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 131 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 78 131 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 131 216 (Polychromatic418967fa.accept_10_7_1_6_1_673
  77 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 131 216 (accept_3_4 76
  131 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 131 216
  (Polychromatic418967fa.accept_10_5_1_6_1_672 75 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 131 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 74 131 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 131 216 (accept_3_4 73 131 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 131 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 72 131 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 131 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 71 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 131 216 (accept_3_4 70 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 131 216 (Polychromatic418967fa.accept_11_3_10_7_1_129 69 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 131 216 (Polychromatic418967fa.accept_16_4_3_8_1_2486 68 131 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 131 216 (accept_3_4 67 131 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 131 216 (Polychromatic418967fa.accept_19_9_17_7_1_12793 66 131
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 131 216
  (Polychromatic418967fa.accept_10_5_1_6_1_672 65 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 131 216 (accept_3_4 64 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 131 216 (Polychromatic418967fa.accept_13_11_1_8_1_1776 63 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 131 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 62 131 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 131 216 (accept_3_4 61 131 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 131 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 60 131 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 131 216
  (Polychromatic418967fa.accept_13_7_1_8_1_1778 59 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 131 216 (accept_3_4 58 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 131 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 57 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 131 216 (Polychromatic418967fa.accept_19_18_17_7_1_8699 56 131 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 131 216 (accept_3_4 55 131 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 131 216 (Polychromatic418967fa.accept_15_9_11_6_1_637 54 131
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 131 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 53 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 131 216 (accept_3_4 52 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 131 216 (Polychromatic418967fa.accept_13_12_1_8_1_1779 51 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 131 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 50 131 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 131 216 (accept_3_4 49 131 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 131 216 (Polychromatic418967fa.accept_13_9_1_8_1_1742 48 131 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 131 216
  (Polychromatic418967fa.accept_10_7_1_6_1_673 47 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 131 216 (accept_3_4 46 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 131 216 (Polychromatic418967fa.accept_10_5_1_6_1_672 45 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 131 216 (Polychromatic418967fa.accept_13_5_1_8_1_1115 44 131 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 131 216 (accept_3_4 43 131 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 131 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 42 131
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 131 216
  (Polychromatic418967fa.accept_14_13_5_6_1_2747 41 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 131 216 (accept_3_4 40 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 131 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 39 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 131 216 (Polychromatic418967fa.accept_13_12_1_8_1_1779 38 131 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 131 216 (accept_3_4 37 131 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 131 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 36 131 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 131 216
  (Polychromatic418967fa.accept_10_5_1_6_1_672 35 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 131 216 (accept_3_4 34 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 131 216 (Polychromatic418967fa.accept_13_7_1_8_1_1778 33 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 131 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 32 131 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 131 216 (accept_3_4 31 131 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 131 216 (Polychromatic418967fa.accept_23_7_16_9_1_12810 30 131 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 131 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 29 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 131 216 (accept_3_4 28 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 131 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 27 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 131 216 (Polychromatic418967fa.accept_20_6_11_16_1_3992 26 131 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 131 216 (accept_3_4 25 131 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 131 216 (Polychromatic418967fa.accept_13_11_1_8_1_1776 24 131
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 131 216
  (Polychromatic418967fa.accept_31_23_7_30_1_12809 23 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 131 216 (accept_3_4 22 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 131 216 (Polychromatic418967fa.accept_16_5_3_8_1_4555 21 131 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 131 216 (Polychromatic418967fa.accept_13_7_1_8_1_1778 20 131
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 131 216 (accept_3_4 19 131
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 131 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 18 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 131 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 17 131 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 131 216 (accept_3_4 16 131 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 131 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 15 131 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 131 216 (Polychromatic418967fa.accept_11_3_10_7_1_129
  14 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 131 216 (accept_3_4 13
  131 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 131 216
  (Polychromatic418967fa.accept_10_2_1_6_1_634 12 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 131 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 11 131 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 131 216 (accept_3_4 10 131 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 131 216 (Polychromatic418967fa.accept_13_9_1_8_1_1742 9 131 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 131 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 8
  131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 131 216 (accept_3_4 7 131
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 131 216
  (Polychromatic418967fa.accept_13_6_1_8_1_1116 6 131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 131 216 (Polychromatic418967fa.accept_10_5_1_6_1_672 5 131 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 131 216 (accept_3_4 4 131 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 131 216 (Polychromatic418967fa.accept_11_3_10_7_1_129 3 131 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 131 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 2
  131 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 131 216 (accept_3_4 1 131
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 131
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 87 130 216
  (Eq.refl Bool.true) (allA_succ_of_gcd 86 130 216 2 43 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 130 216 (Polychromatic418967fa.accept_19_9_16_7_1_1056 85 130
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 130 216 2 42 65 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 130 216 (accept_3_5 83
  130 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 130 216 2 41 65 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 130 216
  (Polychromatic418967fa.accept_17_13_11_12_1_4131 81 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 80 130 216 2 40 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 79 130 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 79 130 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 130 216 2 39 65 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 130 216 (accept_3_5 77 130 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 130 216 2 38 65 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 130 216
  (Polychromatic418967fa.accept_7_5_4_6_1_167 75 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 130 216 2 37 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 130 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 73 130 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 130 216 2 36 65 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 130 216 (accept_3_5 71 130 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 130 216 2 35 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 130 216
  (Polychromatic418967fa.accept_19_12_16_7_1_4456 69 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 68 130 216 2 34 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 67 130 216 (Polychromatic418967fa.accept_17_16_11_12_1_2008 67 130 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 130 216 2 33 65 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 130 216 (accept_3_5 65
  130 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 130 216 2 32 65 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 130 216
  (Polychromatic418967fa.accept_15_3_10_6_1_632 63 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 130 216 2 31 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 130 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 61 130 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 130 216 2 30 65 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 130 216 (accept_3_5 59 130 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 130 216 2 29 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 130 216 (Polychromatic418967fa.accept_11_2_9_7_1_124
  57 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 130 216 2 28 65 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 130 216
  (Polychromatic418967fa.accept_19_17_16_7_1_7213 55 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 54 130 216 2 27 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 53 130 216 (accept_3_5 53 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 130 216 2 26 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 130 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 51 130 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 130 216 2 25 65 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 130 216
  (Polychromatic418967fa.accept_11_5_9_7_1_411 49 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 130 216 2 24 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 130 216 (accept_3_5 47 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 130 216 2 23 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 130 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 45 130 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 130 216 2 22 65 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 130 216
  (Polychromatic418967fa.accept_38_5_16_26_1_12808 43 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 42 130 216 2 21 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 41 130 216 (accept_3_5 41 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 130 216 2 20 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 130 216 (Polychromatic418967fa.accept_20_19_10_16_1_7001 39 130 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 130 216 2 19 65 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 130 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 37 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 130 216 2 18 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 130 216 (accept_3_5 35 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 130 216 2 17 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 130 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 33 130 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 130 216 2 16 65 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 130 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 31 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 130 216 2 15 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 130 216 (accept_3_5 29 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 130 216 2 14 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 27 130 216 (Polychromatic418967fa.accept_11_5_9_7_1_411 27 130 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 130 216 2 13 65 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 130 216
  (Polychromatic418967fa.accept_19_6_16_7_1_11433 25 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 24 130 216 2 12 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 23 130 216 (accept_3_5 23 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 130 216 2 11 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 130 216 (Polychromatic418967fa.accept_19_2_16_7_1_11424 21 130 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 130 216 2 10 65 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 130 216
  (Polychromatic418967fa.accept_7_5_4_6_1_167 19 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 130 216 2 9 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 130 216 (accept_3_5 17 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 130 216 2 8 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 15 130 216 (Polychromatic418967fa.accept_20_15_10_16_1_8506 15 130 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 130 216 2 7 65 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 130 216
  (Polychromatic418967fa.accept_11_2_9_7_1_124 13 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 130 216 2 6 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 130 216 (accept_3_5 11 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 130 216 2 5 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 130 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 9 130 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 130 216 2 4 65 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 130 216
  (Polychromatic418967fa.accept_21_7_4_6_1_11287 7 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 130 216 2 3 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 130 216 (accept_3_5 5 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 130
  216 2 2 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3
  130 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 3 130 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 2 130 216 2 1 65 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 1 130 216 (Polychromatic418967fa.accept_15_1_10_6_1_631 1 130 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 130
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 88 129 216
  (Eq.refl Bool.true) (allA_succ_of_gcd 87 129 216 3 29 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 129 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 86 129 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 129 216
  (Polychromatic418967fa.accept_10_5_9_6_1_697 85 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 129 216 3 28 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 129 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 83 129 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 129 216 (Polychromatic418967fa.accept_13_4_12_8_1_197
  82 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 81 129 216 3 27 43 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 80 129 216
  (Polychromatic418967fa.accept_14_10_3_6_1_2728 80 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 129 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 79 129 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 129 216 3 26 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 129 216 (Polychromatic418967fa.accept_21_14_3_6_1_8231
  77 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 129 216
  (Polychromatic418967fa.accept_15_1_9_6_1_1323 76 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 129 216 3 25 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 129 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 74 129 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 129 216 (Polychromatic418967fa.accept_10_3_9_6_1_94
  73 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 129 216 3 24 43 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 129 216
  (Polychromatic418967fa.accept_15_11_9_6_1_1321 71 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 129 216 (Polychromatic418967fa.accept_11_4_8_7_1_819 70 129 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 129 216 3 23 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 129 216 (Polychromatic418967fa.accept_16_4_1_8_1_835
  68 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 129 216
  (Polychromatic418967fa.accept_7_4_3_6_1_340 67 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 129 216 3 22 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 129 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 65 129 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 129 216 (Polychromatic418967fa.accept_15_4_9_6_1_627
  64 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 129 216 3 21 43 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 129 216
  (Polychromatic418967fa.accept_13_10_12_8_1_2550 62 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 129 216 (Polychromatic418967fa.accept_13_9_12_8_1_570 61 129 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 129 216 3 20 43 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 129 216
  (Polychromatic418967fa.accept_11_4_8_7_1_819 59 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 129 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 58 129 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 129 216 3 19 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 129 216 (Polychromatic418967fa.accept_13_4_12_8_1_197
  56 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 129 216
  (Polychromatic418967fa.accept_10_5_9_6_1_697 55 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 129 216 3 18 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 129 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 53 129 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 129 216
  (Polychromatic418967fa.accept_14_10_3_6_1_2728 52 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 129 216 3 17 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 129 216 (Polychromatic418967fa.accept_19_12_15_7_1_11432 50 129 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 129 216
  (Polychromatic418967fa.accept_13_10_12_8_1_2550 49 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 48 129 216 3 16 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 47 129 216 (Polychromatic418967fa.accept_16_15_1_8_1_1585 47 129 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 129 216
  (Polychromatic418967fa.accept_7_4_3_6_1_340 46 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 129 216 3 15 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 129 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 44 129 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 129 216 (Polychromatic418967fa.accept_10_3_9_6_1_94
  43 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 129 216 3 14 43 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 129 216
  (Polychromatic418967fa.accept_15_11_9_6_1_1321 41 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 129 216 (Polychromatic418967fa.accept_13_1_12_8_1_1818 40 129 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 129 216 3 13 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 129 216 (Polychromatic418967fa.accept_14_10_3_6_1_2728
  38 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 129 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 37 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 129 216 3 12 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 129 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 35 129 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 129 216 (Polychromatic418967fa.accept_15_4_9_6_1_627
  34 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 129 216 3 11 43 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 129 216
  (Polychromatic418967fa.accept_7_4_3_6_1_340 32 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 129 216 (Polychromatic418967fa.accept_13_5_12_8_1_198 31 129 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 129 216 3 10 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 129 216 (Polychromatic418967fa.accept_15_14_9_6_1_5093
  29 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 129 216
  (Polychromatic418967fa.accept_16_12_1_8_1_5767 28 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 129 216 3 9 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 129 216 (Polychromatic418967fa.accept_11_4_8_7_1_819 26 129 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 129 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 25 129 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 129 216 3 8 43 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 129 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 23 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 129 216 (Polychromatic418967fa.accept_13_9_12_8_1_570 22 129 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 129 216 3 7 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 129 216 (Polychromatic418967fa.accept_13_7_12_8_1_199
  20 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 129 216
  (Polychromatic418967fa.accept_15_4_9_6_1_627 19 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 129 216 3 6 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 129 216 (Polychromatic418967fa.accept_13_4_12_8_1_197 17 129 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 129 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 16 129 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 129 216 3 5 43 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 129 216
  (Polychromatic418967fa.accept_13_1_12_8_1_1818 14 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 129 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 13 129 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 129 216 3 4 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 129 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 11
  129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 129 216
  (Polychromatic418967fa.accept_13_10_12_8_1_2550 10 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 9 129 216 3 3 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 8 129 216 (Polychromatic418967fa.accept_17_8_10_12_1_5335 8 129 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 129 216
  (Polychromatic418967fa.accept_13_7_12_8_1_199 7 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 129 216 3 2 43 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 129 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 5 129 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 129 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 4 129 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 129 216 3 1 43 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 129 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 2 129 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 129 216 (Polychromatic418967fa.accept_13_1_12_8_1_1818 1 129 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 129
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 89 128 216
  (Eq.refl Bool.true) (allA_succ_of_gcd 88 128 216 8 11 16 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 128 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 87 128 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 128 216 2 43 64 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 128 216 (accept_3_4 85
  128 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 128 216 4 21 32 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 128 216
  (Polychromatic418967fa.accept_10_3_8_6_1_326 83 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 128 216 2 41 64 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 128 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 81 128 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 128 216 8 10 16 27 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 128 216 (accept_3_4 79 128 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 128 216 2 39 64 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 128 216 (Polychromatic418967fa.accept_15_2_8_6_1_1340
  77 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 128 216 4 19 32 54
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 128 216
  (Polychromatic418967fa.accept_13_10_11_8_1_1770 75 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 74 128 216 2 37 64 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 73 128 216 (accept_3_4 73 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 128 216 8 9 16 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 128 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 71 128 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 128 216 2 35 64 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 128 216 (Polychromatic418967fa.accept_13_4_11_8_1_1768
  69 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 128 216 4 17 32 54
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 128 216
  (accept_3_4 67 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 128 216 2 33 64 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 128 216
  (Polychromatic418967fa.accept_17_14_9_12_1_5350 65 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 64 128 216 8 8 16 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 63 128 216 (Polychromatic418967fa.accept_10_3_8_6_1_326 63 128 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 128 216 2 31 64 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 128 216 (accept_3_4 61 128 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 128 216 4 15 32 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 128 216
  (Polychromatic418967fa.accept_7_3_2_6_1_56 59 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 128 216 2 29 64 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 128 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 57 128 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 128 216 8 7 16 27 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 128 216 (accept_3_4 55 128 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 128 216 2 27 64 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 128 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 53
  128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 128 216 4 13 32 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 128 216
  (Polychromatic418967fa.accept_21_9_2_6_1_12807 51 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 128 216 2 25 64 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 128 216 (accept_3_4 49 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 128 216 8 6 16 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 128 216 (Polychromatic418967fa.accept_15_2_8_6_1_1340 47 128 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 128 216 2 23 64 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 128 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 45
  128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 128 216 4 11 32 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 128 216 (accept_3_4 43
  128 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 128 216 2 21 64 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 128 216
  (Polychromatic418967fa.accept_19_3_14_7_1_7204 41 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 128 216 8 5 16 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 39 128 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 39 128 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 128 216 2 19 64 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 128 216 (accept_3_4 37 128 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 36 128 216 4 9 32 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 128 216 (Polychromatic418967fa.accept_13_9_11_8_1_195 35 128
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 128 216 2 17 64 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 128 216
  (Polychromatic418967fa.accept_10_3_8_6_1_326 33 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 128 216 8 4 16 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 31 128 216 (accept_3_4 31 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30
  128 216 2 15 64 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 128 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 29 128 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 128 216 4 7 32 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 128 216 (Polychromatic418967fa.accept_13_1_11_8_1_2562
  27 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 128 216 2 13 64 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 128 216
  (accept_3_4 25 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 128 216 8 3 16 27 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 128 216
  (Polychromatic418967fa.accept_10_3_8_6_1_326 23 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 128 216 2 11 64 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 128 216 (Polychromatic418967fa.accept_17_4_9_12_1_9167 21 128 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 128 216 4 5 32 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 128 216 (accept_3_4 19 128 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 128 216 2 9 64 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 128 216
  (Polychromatic418967fa.accept_7_3_2_6_1_56 17 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 128 216 8 2 16 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 15 128 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 15 128 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 128 216 2 7 64 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 128 216 (accept_3_4 13 128 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 12 128 216 4 3 32 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 128 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 11 128 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 128 216 2 5 64 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 128 216
  (Polychromatic418967fa.accept_13_9_11_8_1_195 9 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 128 216 8 1 16 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 128 216 (accept_3_4 7 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 128
  216 2 3 64 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  128 216 (Polychromatic418967fa.accept_17_5_9_12_1_9156 5 128 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 128 216 4 1 32 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 3 128 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 3 128 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 128 216 2 1 64 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 128 216 (accept_3_4 1 128 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 128
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 90 127 216
  (Eq.refl Bool.true) (allA_succ_of_accept 89 127 216 (accept_3_5 89 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 127 216 (Polychromatic418967fa.accept_15_13_7_6_1_682 88 127 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 127 216 (Polychromatic418967fa.accept_15_12_7_6_1_4013 87 127
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 127 216 (accept_3_5 86 127
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 127 216
  (Polychromatic418967fa.accept_13_7_10_8_1_567 85 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 127 216 (Polychromatic418967fa.accept_16_4_15_8_1_2413 84 127 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 127 216 (accept_3_5 83 127 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 127 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 82 127 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 127 216 (Polychromatic418967fa.accept_10_1_7_6_1_91
  81 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 127 216 (accept_3_5 80
  127 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 127 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 79 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 127 216 (Polychromatic418967fa.accept_11_1_6_7_1_116 78 127 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 127 216 (accept_3_5 77 127 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 127 216 (Polychromatic418967fa.accept_13_11_10_8_1_1804 76 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 127 216
  (Polychromatic418967fa.accept_7_5_1_6_1_163 75 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 127 216 (accept_3_5 74 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 127 216 (Polychromatic418967fa.accept_10_3_7_6_1_659 73 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 127 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 72 127 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 127 216 (accept_3_5 71 127 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 127 216 (Polychromatic418967fa.accept_13_5_10_8_1_1127 70 127 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 127 216
  (Polychromatic418967fa.accept_13_4_10_8_1_1817 69 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 127 216 (accept_3_5 68 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 127 216 (Polychromatic418967fa.accept_11_1_6_7_1_116 67 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 127 216 (Polychromatic418967fa.accept_19_9_13_7_1_5830 66 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 127 216 (accept_3_5 65 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 127 216 (Polychromatic418967fa.accept_13_12_10_8_1_3343 64 127
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 127 216
  (Polychromatic418967fa.accept_10_3_7_6_1_659 63 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 127 216 (accept_3_5 62 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 127 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 61 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 127 216 (Polychromatic418967fa.accept_16_12_15_8_1_4586 60 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 127 216 (accept_3_5 59 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 127 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 58 127 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 127 216
  (Polychromatic418967fa.accept_13_5_10_8_1_1127 57 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 127 216 (accept_3_5 56 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 127 216 (Polychromatic418967fa.accept_16_7_15_8_1_278 55 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 127 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 54 127 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 127 216 (accept_3_5 53 127 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 127 216 (Polychromatic418967fa.accept_16_4_15_8_1_2413 52 127 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 127 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 51 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 127 216 (accept_3_5 50 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 127 216 (Polychromatic418967fa.accept_14_7_1_6_1_3514 49 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 127 216 (Polychromatic418967fa.accept_22_4_17_18_1_12777 48 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 127 216 (accept_3_5 47 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 127 216 (Polychromatic418967fa.accept_13_7_10_8_1_567 46 127
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 127 216
  (Polychromatic418967fa.accept_11_1_6_7_1_116 45 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 127 216 (accept_3_5 44 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 127 216 (Polychromatic418967fa.accept_10_3_7_6_1_659 43 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 127 216 (Polychromatic418967fa.accept_15_12_7_6_1_4013 42 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 127 216 (accept_3_5 41 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 127 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 40 127 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 127 216
  (Polychromatic418967fa.accept_16_7_15_8_1_278 39 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 127 216 (accept_3_5 38 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 127 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 37 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 127 216 (Polychromatic418967fa.accept_16_4_15_8_1_2413 36 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 127 216 (accept_3_5 35 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 127 216 (Polychromatic418967fa.accept_11_1_6_7_1_116 34 127
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 127 216
  (Polychromatic418967fa.accept_7_5_1_6_1_163 33 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 127 216 (accept_3_5 32 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 127 216 (Polychromatic418967fa.accept_10_1_7_6_1_91 31 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 127 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 30 127 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 127 216 (accept_3_5 29 127 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 127 216 (Polychromatic418967fa.accept_13_2_10_8_1_1126 28 127 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 127 216
  (Polychromatic418967fa.accept_15_12_7_6_1_4013 27 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 127 216 (accept_3_5 26 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 127 216 (Polychromatic418967fa.accept_13_12_10_8_1_3343 25 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 127 216 (Polychromatic418967fa.accept_13_11_10_8_1_1804 24 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 127 216 (accept_3_5 23 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 127 216 (Polychromatic418967fa.accept_17_5_8_12_1_6609 22 127
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 127 216
  (Polychromatic418967fa.accept_10_1_7_6_1_91 21 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 127 216 (accept_3_5 20 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 127 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 19 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 127 216 (Polychromatic418967fa.accept_13_5_10_8_1_1127 18 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 127 216 (accept_3_5 17 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 127 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 16 127 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 127 216
  (Polychromatic418967fa.accept_13_2_10_8_1_1126 15 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 127 216 (accept_3_5 14 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 127 216 (Polychromatic418967fa.accept_10_3_7_6_1_659 13 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 127 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 12 127 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 127 216 (accept_3_5 11 127 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 127 216 (Polychromatic418967fa.accept_17_10_8_12_1_6559 10 127 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 127 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 9 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 127 216 (accept_3_5 8 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  127 216 (Polychromatic418967fa.accept_13_7_10_8_1_567 7 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 127 216 (Polychromatic418967fa.accept_19_6_13_7_1_4464 6 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 127 216 (accept_3_5 5 127 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 127 216 (Polychromatic418967fa.accept_13_4_10_8_1_1817 4 127
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 127 216
  (Polychromatic418967fa.accept_10_3_7_6_1_659 3 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 127 216 (accept_3_5 2 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  127 216 (Polychromatic418967fa.accept_10_1_7_6_1_91 1 127 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 127
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 91 126 216
  (Eq.refl Bool.true) (allA_succ_of_gcd 90 126 216 18 5 7 12 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 89 126 216 (Polychromatic418967fa.accept_13_11_9_8_1_1125 89 126 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 126 216 2 44 63 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 126 216 3 29 42 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 126 216 2 43 63 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 126 216
  (Polychromatic418967fa.accept_13_7_9_8_1_188 85 126 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 126 216 6 14 21 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 126 216 (Polychromatic418967fa.accept_22_17_16_18_1_11271 83 126 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 126 216 2 41 63 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 126 216 9 9 14 24 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 126 216 2 40 63 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 126 216
  (Polychromatic418967fa.accept_13_1_9_8_1_1734 79 126 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 126 216 6 13 21 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 126 216 (Polychromatic418967fa.accept_13_12_9_8_1_2595 77 126 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 126 216 2 38 63 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 126 216 3 25 42 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 126 216 2 37 63 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 126 216
  (Polychromatic418967fa.accept_17_5_7_12_1_1951 73 126 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 126 216 18 4 7 12 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 126 216 (Polychromatic418967fa.accept_17_3_7_12_1_2016 71 126 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 126 216 2 35 63 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 126 216 3 23 42 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 126 216 2 34 63 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 126 216
  (Polychromatic418967fa.accept_20_7_6_16_1_11369 67 126 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 66 126 216 6 11 21 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 65 126 216 (Polychromatic418967fa.accept_19_8_12_7_1_11458 65 126 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 126 216 2 32 63 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 126 216 9 7 14 24 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 126 216 2 31 63 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 126 216
  (Polychromatic418967fa.accept_19_4_12_7_1_5839 61 126 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 126 216 6 10 21 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 126 216 (Polychromatic418967fa.accept_13_7_9_8_1_188 59 126 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 126 216 2 29 63 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 126 216 3 19 42 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 126 216 2 28 63 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 126 216
  (Polychromatic418967fa.accept_13_3_9_8_1_4202 55 126 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 126 216 18 3 7 12 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 126 216 (Polychromatic418967fa.accept_11_9_5_7_1_815 53 126 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 126 216 2 26 63 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 126 216 3 17 42 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 126 216 2 25 63 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 126 216
  (Polychromatic418967fa.accept_19_11_12_7_1_3188 49 126 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 48 126 216 6 8 21 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 47 126 216 (Polychromatic418967fa.accept_20_7_6_16_1_11369 47 126 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 126 216 2 23 63 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 126 216 9 5 14 24 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 126 216 2 22 63 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 126 216
  (Polychromatic418967fa.accept_13_4_9_8_1_1736 43 126 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 126 216 6 7 21 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 126 216 (Polychromatic418967fa.accept_19_3_12_7_1_10004 41 126 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 126 216 2 20 63 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 126 216 3 13 42 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 126 216 2 19 63 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 126 216
  (Polychromatic418967fa.accept_13_11_9_8_1_1125 37 126 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 126 216 18 2 7 12 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 126 216 (Polychromatic418967fa.accept_19_16_12_7_1_8712 35 126 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 126 216 2 17 63 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 126 216 3 11 42 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 126 216 2 16 63 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 126 216
  (Polychromatic418967fa.accept_11_9_5_7_1_815 31 126 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 126 216 6 5 21 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 126 216 (Polychromatic418967fa.accept_13_3_9_8_1_4202 29 126 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 126 216 2 14 63 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 126 216 9 3 14 24 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 126 216 2 13 63 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 126 216
  (Polychromatic418967fa.accept_13_12_9_8_1_2595 25 126 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 126 216 6 4 21 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 126 216 (Polychromatic418967fa.accept_19_4_12_7_1_5839 23 126 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 126 216 2 11 63 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 126 216 3 7 42 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 126 216 2 10 63 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 126 216
  (Polychromatic418967fa.accept_17_2_7_12_1_1078 19 126 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 126 216 18 1 7 12 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 126 216 (Polychromatic418967fa.accept_13_4_9_8_1_1736 17 126 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 126 216 2 8 63 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 126 216 3 5 42 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 126 216 2 7 63 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 126 216
  (Polychromatic418967fa.accept_22_13_16_18_1_8091 13 126 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 126 216 6 2 21 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 126 216 (Polychromatic418967fa.accept_13_11_9_8_1_1125 11 126 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 126 216 2 5 63 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 126 216 9 1 14 24 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 126 216 2 4 63 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 126 216
  (Polychromatic418967fa.accept_13_7_9_8_1_188 7 126 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 126 216 6 1 21 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 126 216 (Polychromatic418967fa.accept_17_5_7_12_1_1951 5 126 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 126 216 2 2 63 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 126 216 3 1 42 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 126 216 2 1 63 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 126 216 (Polychromatic418967fa.accept_13_1_9_8_1_1734 1
  126 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 126
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 92 125 216
  (Eq.refl Bool.true) (allA_succ_of_accept 91 125 216 (accept_3_4 91 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 90 125 216 (Polychromatic418967fa.accept_19_14_11_7_1_7236 90 125 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 125 216 (Polychromatic418967fa.accept_10_9_5_6_1_691
  89 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 125 216 (accept_3_4 88
  125 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 125 216
  (Polychromatic418967fa.accept_15_12_5_6_1_2148 87 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 125 216 (Polychromatic418967fa.accept_15_11_5_6_1_669 86 125 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 125 216 (accept_3_4 85 125 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 125 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 84 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 125 216
  (Polychromatic418967fa.accept_16_3_13_8_1_1594 83 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 125 216 (accept_3_4 82 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 125 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 81 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 125 216 (Polychromatic418967fa.accept_11_3_4_7_1_114 80 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 125 216 (accept_3_4 79 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 125 216 (Polychromatic418967fa.accept_15_3_5_6_1_4005 78 125
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 125 216
  (Polychromatic418967fa.accept_14_7_13_6_1_1177 77 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 125 216 (accept_3_4 76 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 125 216 (Polychromatic418967fa.accept_14_5_13_6_1_3574 75 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 125 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 74 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 125 216 (accept_3_4 73 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 125 216 (Polychromatic418967fa.accept_15_12_5_6_1_2148 72 125
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 125 216
  (Polychromatic418967fa.accept_10_1_5_6_1_649 71 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 125 216 (accept_3_4 70 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 125 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 69 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 125 216 (Polychromatic418967fa.accept_14_12_13_6_1_1140 68 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 125 216 (accept_3_4 67 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 125 216 (Polychromatic418967fa.accept_19_9_11_7_1_5836 66 125
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 125 216
  (Polychromatic418967fa.accept_19_8_11_7_1_11474 65 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 125 216 (accept_3_4 64 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 125 216 (Polychromatic418967fa.accept_11_8_4_7_1_1303 63 125 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 125 216 (Polychromatic418967fa.accept_17_11_6_12_1_5348 62 125
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 125 216 (accept_3_4 61 125
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 125 216
  (Polychromatic418967fa.accept_16_12_13_8_1_2409 60 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 125 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 59 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 125 216 (accept_3_4 58 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 125 216 (Polychromatic418967fa.accept_15_12_5_6_1_2148 57 125
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 125 216
  (Polychromatic418967fa.accept_15_11_5_6_1_669 56 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 125 216 (accept_3_4 55 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 125 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 54 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 125 216 (Polychromatic418967fa.accept_16_5_13_8_1_2454 53 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 125 216 (accept_3_4 52 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 125 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 51 125
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 125 216
  (Polychromatic418967fa.accept_19_12_11_7_1_5837 50 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 125 216 (accept_3_4 49 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 125 216 (Polychromatic418967fa.accept_15_3_5_6_1_4005 48 125 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 125 216 (Polychromatic418967fa.accept_11_3_4_7_1_114 47 125
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 125 216 (accept_3_4 46 125
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 125 216
  (Polychromatic418967fa.accept_17_11_6_12_1_5348 45 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 125 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 44 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 125 216 (accept_3_4 43 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 125 216 (Polychromatic418967fa.accept_15_12_5_6_1_2148 42 125
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 125 216
  (Polychromatic418967fa.accept_10_1_5_6_1_649 41 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 125 216 (accept_3_4 40 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 125 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 39 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 125 216 (Polychromatic418967fa.accept_20_18_5_16_1_5425 38 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 125 216 (accept_3_4 37 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 125 216 (Polychromatic418967fa.accept_11_3_4_7_1_114 36 125
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 125 216
  (Polychromatic418967fa.accept_14_7_13_6_1_1177 35 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 125 216 (accept_3_4 34 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 125 216 (Polychromatic418967fa.accept_14_5_13_6_1_3574 33 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 125 216 (Polychromatic418967fa.accept_19_13_11_7_1_4451 32 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 125 216 (accept_3_4 31 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 125 216 (Polychromatic418967fa.accept_11_8_4_7_1_1303 30 125
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 125 216
  (Polychromatic418967fa.accept_10_9_5_6_1_691 29 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 125 216 (accept_3_4 28 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 125 216 (Polychromatic418967fa.accept_15_12_5_6_1_2148 27 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 125 216 (Polychromatic418967fa.accept_14_12_13_6_1_1140 26 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 125 216 (accept_3_4 25 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 125 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 24 125
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 125 216
  (Polychromatic418967fa.accept_19_4_11_7_1_7210 23 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 125 216 (accept_3_4 22 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 125 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 21 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 125 216 (Polychromatic418967fa.accept_16_4_13_8_1_3424 20 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 125 216 (accept_3_4 19 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 125 216 (Polychromatic418967fa.accept_15_3_5_6_1_4005 18 125
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 125 216
  (Polychromatic418967fa.accept_31_17_1_30_1_12806 17 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 125 216 (accept_3_4 16 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 125 216 (Polychromatic418967fa.accept_19_15_11_7_1_8711 15 125 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 125 216 (Polychromatic418967fa.accept_10_4_5_6_1_651
  14 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 125 216 (accept_3_4 13
  125 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 125 216
  (Polychromatic418967fa.accept_14_12_13_6_1_1140 12 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 125 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 11 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 125 216 (accept_3_4 10 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 125 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 9 125 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 125 216
  (Polychromatic418967fa.accept_11_8_4_7_1_1303 8 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 125 216 (accept_3_4 7 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  125 216 (Polychromatic418967fa.accept_26_6_21_8_1_12805 6 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 125 216 (Polychromatic418967fa.accept_14_5_13_6_1_3574 5 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 125 216 (accept_3_4 4 125 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 125 216 (Polychromatic418967fa.accept_11_3_4_7_1_114 3 125 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 125 216
  (Polychromatic418967fa.accept_17_2_6_12_1_7912 2 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 125 216 (accept_3_4 1 125 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 125
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 93 124 216
  (Eq.refl Bool.true) (allA_succ_of_gcd 92 124 216 4 23 31 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 124 216 (Polychromatic418967fa.accept_16_11_12_8_1_1592 91 124
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 124 216 2 45 62 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 124 216 (accept_3_5 89
  124 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 124 216 4 22 31 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 124 216
  (Polychromatic418967fa.accept_11_10_3_7_1_2564 87 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 124 216 2 43 62 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 124 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 85 124 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 124 216 4 21 31 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 124 216 (accept_3_5 83 124 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 124 216 2 41 62 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 124 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 81
  124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 124 216 4 20 31 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 124 216
  (Polychromatic418967fa.accept_13_1_7_8_1_1796 79 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 124 216 2 39 62 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 124 216 (accept_3_5 77 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 124 216 4 19 31 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 124 216 (Polychromatic418967fa.accept_10_5_4_6_1_319 75 124 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 124 216 2 37 62 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 124 216
  (Polychromatic418967fa.accept_15_13_4_6_1_3046 73 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 124 216 4 18 31 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 124 216 (accept_3_5 71 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 124 216 2 35 62 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 124 216 (Polychromatic418967fa.accept_14_13_12_6_1_2735 69 124 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 124 216 4 17 31 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 124 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 67 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 124 216 2 33 62 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 124 216 (accept_3_5 65 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 124 216 4 16 31 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 124 216 (Polychromatic418967fa.accept_16_15_12_8_1_4585 63 124 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 124 216 2 31 62 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 124 216
  (Polychromatic418967fa.accept_13_9_7_8_1_1122 61 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 124 216 4 15 31 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 124 216 (accept_3_5 59 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 124 216 2 29 62 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 124 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 57 124 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 124 216 4 14 31 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 124 216
  (Polychromatic418967fa.accept_10_5_4_6_1_319 55 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 124 216 2 27 62 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 124 216 (accept_3_5 53 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 124 216 4 13 31 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 124 216 (Polychromatic418967fa.accept_13_12_7_8_1_1104 51 124 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 124 216 2 25 62 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 124 216
  (Polychromatic418967fa.accept_13_10_7_8_1_1794 49 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 124 216 4 12 31 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 124 216 (accept_3_5 47 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 124 216 2 23 62 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 124 216 (Polychromatic418967fa.accept_10_5_4_6_1_319 45 124 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 124 216 4 11 31 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 124 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 43 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 124 216 2 21 62 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 124 216 (accept_3_5 41 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 124 216 4 10 31 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 124 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 39 124 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 124 216 2 19 62 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 124 216
  (Polychromatic418967fa.accept_11_4_3_7_1_828 37 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 124 216 4 9 31 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 124 216 (accept_3_5 35 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34
  124 216 2 17 62 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 33 124 216 (Polychromatic418967fa.accept_16_1_12_8_1_2405 33 124 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 124 216 4 8 31 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 124 216
  (Polychromatic418967fa.accept_16_15_12_8_1_4585 31 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 30 124 216 2 15 62 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 124 216 (accept_3_5 29 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 124 216 4 7 31 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 124 216 (Polychromatic418967fa.accept_13_1_7_8_1_1796 27 124 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 124 216 2 13 62 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 124 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 25
  124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 124 216 4 6 31 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 124 216 (accept_3_5 23
  124 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 124 216 2 11 62 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 124 216
  (Polychromatic418967fa.accept_11_10_3_7_1_2564 21 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 124 216 4 5 31 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 124 216 (Polychromatic418967fa.accept_16_3_12_8_1_808 19 124 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 124 216 2 9 62 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 124 216 (accept_3_5 17 124 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 16 124 216 4 4 31 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 124 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 15 124 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 124 216 2 7 62 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 124 216
  (Polychromatic418967fa.accept_14_13_12_6_1_2735 13 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 124 216 4 3 31 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 124 216 (accept_3_5 11 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 124 216 2 5 62 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 124 216 (Polychromatic418967fa.accept_13_9_7_8_1_1122 9 124 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 124 216 4 2 31 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 124 216 (Polychromatic418967fa.accept_16_7_12_8_1_2450
  7 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 124 216 2 3 62 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 124 216 (accept_3_5 5
  124 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 124 216 4 1 31 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 124 216
  (Polychromatic418967fa.accept_13_3_7_8_1_4192 3 124 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 124 216 2 1 62 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 124 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 1 124 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 124
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 94 123
  216 (Eq.refl Bool.true) (allA_succ_of_gcd 93 123 216 3 31 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 123 216 (Polychromatic418967fa.accept_13_1_6_8_1_208 92 123 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 123 216
  (Polychromatic418967fa.accept_15_1_3_6_1_621 91 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 123 216 3 30 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 123 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 89 123 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 123 216 (Polychromatic418967fa.accept_10_8_3_6_1_685
  88 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 87 123 216 3 29 41 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 86 123 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 86 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 123 216 (Polychromatic418967fa.accept_15_10_3_6_1_3042 85 123 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 123 216 3 28 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 123 216 (Polychromatic418967fa.accept_16_3_11_8_1_830
  83 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 123 216
  (Polychromatic418967fa.accept_7_5_4_6_1_167 82 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 123 216 3 27 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 123 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 80 123 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 123 216 (Polychromatic418967fa.accept_7_2_4_6_1_166
  79 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 123 216 3 26 41 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 123 216
  (Polychromatic418967fa.accept_10_7_3_6_1_644 77 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 123 216 (Polychromatic418967fa.accept_13_11_6_8_1_1121 76 123 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 123 216 3 25 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 123 216 (Polychromatic418967fa.accept_19_17_9_7_1_3171
  74 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 123 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 73 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 123 216 3 24 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 123 216 (Polychromatic418967fa.accept_15_11_3_6_1_1306 71 123 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 123 216
  (Polychromatic418967fa.accept_15_10_3_6_1_3042 70 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 123 216 3 23 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 123 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 68 123 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 123 216 (Polychromatic418967fa.accept_10_7_3_6_1_644
  67 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 123 216 3 22 41 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 123 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 65 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 123 216 (Polychromatic418967fa.accept_11_9_2_7_1_1298 64 123 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 63 123 216 3 21 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 62 123 216 (Polychromatic418967fa.accept_19_5_9_7_1_3137
  62 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 123 216
  (Polychromatic418967fa.accept_7_5_4_6_1_167 61 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 123 216 3 20 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 123 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 59 123 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 123 216 (Polychromatic418967fa.accept_7_2_4_6_1_166
  58 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 123 216 3 19 41 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 123 216
  (Polychromatic418967fa.accept_15_11_3_6_1_1306 56 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 123 216 (Polychromatic418967fa.accept_15_10_3_6_1_3042 55 123 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 123 216 3 18 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 123 216 (Polychromatic418967fa.accept_11_9_2_7_1_1298
  53 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 123 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 52 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 123 216 3 17 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 123 216 (Polychromatic418967fa.accept_13_11_6_8_1_1121 50 123 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 123 216
  (Polychromatic418967fa.accept_10_9_3_6_1_686 49 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 123 216 3 16 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 123 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 47 123 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 123 216 (Polychromatic418967fa.accept_15_1_3_6_1_621
  46 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 45 123 216 3 15 41 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 44 123 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 44 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 123 216 (Polychromatic418967fa.accept_17_9_4_12_1_2958 43 123 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 123 216 3 14 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 123 216 (Polychromatic418967fa.accept_13_2_6_8_1_1092
  41 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 123 216
  (Polychromatic418967fa.accept_7_5_4_6_1_167 40 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 123 216 3 13 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 123 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 38 123 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 123 216 (Polychromatic418967fa.accept_7_2_4_6_1_166
  37 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 123 216 3 12 41 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 123 216
  (Polychromatic418967fa.accept_15_5_3_6_1_2128 35 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 123 216 (Polychromatic418967fa.accept_21_13_18_6_1_6676 34 123 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 123 216 3 11 41 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 123 216
  (Polychromatic418967fa.accept_19_13_9_7_1_2038 32 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 123 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 31 123 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 123 216 3 10 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 123 216 (Polychromatic418967fa.accept_10_9_3_6_1_686
  29 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 123 216
  (Polychromatic418967fa.accept_10_8_3_6_1_685 28 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 123 216 3 9 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 123 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 26 123 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 123 216 (Polychromatic418967fa.accept_15_10_3_6_1_3042 25 123
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 123 216 3 8 41 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 123 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 23 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 123 216 (Polychromatic418967fa.accept_23_22_8_9_1_12804 22 123 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 123 216 3 7 41 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 123 216
  (Polychromatic418967fa.accept_11_9_2_7_1_1298 20 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 123 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 19 123 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 123 216 3 6 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 123 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 17
  123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 123 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 16 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 15 123 216 3 5 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 14 123 216 (Polychromatic418967fa.accept_13_1_6_8_1_208 14 123 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 123 216 (Polychromatic418967fa.accept_16_13_11_8_1_2449 13 123
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 123 216 3 4 41 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 123 216
  (Polychromatic418967fa.accept_13_11_6_8_1_1121 11 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 123 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 10 123 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 123 216 3 3 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 123 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 8 123 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 123 216
  (Polychromatic418967fa.accept_10_7_3_6_1_644 7 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 123 216 3 2 41 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 123 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 5 123 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 123 216 (Polychromatic418967fa.accept_16_4_11_8_1_1574 4 123
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 123 216 3 1 41 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 123 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 2 123 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 123 216 (Polychromatic418967fa.accept_13_1_6_8_1_208 1 123 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 123
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 95 122
  216 (Eq.refl Bool.true) (allA_succ_of_gcd 94 122 216 2 47 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 122 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 93 122 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 122 216 2 46 61 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 122 216 (accept_3_4 91
  122 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 122 216 2 45 61 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 122 216
  (Polychromatic418967fa.accept_26_11_18_8_1_11018 89 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 88 122 216 2 44 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 87 122 216 (Polychromatic418967fa.accept_14_3_10_6_1_1136 87 122 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 122 216 2 43 61 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 122 216 (accept_3_4 85 122 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 122 216 2 42 61 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 122 216
  (Polychromatic418967fa.accept_11_6_1_7_1_1315 83 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 122 216 2 41 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 122 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 81 122 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 122 216 2 40 61 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 122 216 (accept_3_4 79 122 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 122 216 2 39 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 122 216 (Polychromatic418967fa.accept_13_12_5_8_1_1101
  77 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 122 216 2 38 61 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 122 216
  (Polychromatic418967fa.accept_13_10_5_8_1_2555 75 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 122 216 2 37 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 122 216 (accept_3_4 73 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 122 216 2 36 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 122 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 71 122 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 122 216 2 35 61 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 122 216
  (Polychromatic418967fa.accept_19_12_8_7_1_7209 69 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 122 216 2 34 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 122 216 (accept_3_4 67 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 122 216 2 33 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 122 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 65 122 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 122 216 2 32 61 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 122 216
  (Polychromatic418967fa.accept_19_6_8_7_1_10023 63 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 122 216 2 31 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 122 216 (accept_3_4 61 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 122 216 2 30 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 122 216 (Polychromatic418967fa.accept_14_3_10_6_1_1136 59 122 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 122 216 2 29 61 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 122 216
  (Polychromatic418967fa.accept_15_12_2_6_1_2127 57 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 122 216 2 28 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 122 216 (accept_3_4 55 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 122 216 2 27 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 122 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 53 122 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 122 216 2 26 61 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 122 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 51 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 122 216 2 25 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 122 216 (accept_3_4 49 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 122 216 2 24 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 122 216 (Polychromatic418967fa.accept_19_9_8_7_1_2061 47 122 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 122 216 2 23 61 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 122 216
  (Polychromatic418967fa.accept_14_3_10_6_1_1136 45 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 122 216 2 22 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 122 216 (accept_3_4 43 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 122 216 2 21 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 122 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 41 122 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 122 216 2 20 61 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 122 216
  (Polychromatic418967fa.accept_7_4_3_6_1_340 39 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 122 216 2 19 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 122 216 (accept_3_4 37 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 122 216 2 18 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 122 216 (Polychromatic418967fa.accept_19_16_8_7_1_7226 35 122 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 122 216 2 17 61 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 122 216
  (Polychromatic418967fa.accept_19_14_8_7_1_12706 33 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 32 122 216 2 16 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 31 122 216 (accept_3_4 31 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 122 216 2 15 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 122 216 (Polychromatic418967fa.accept_13_3_5_8_1_1099 29 122 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 122 216 2 14 61 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 122 216
  (Polychromatic418967fa.accept_13_1_5_8_1_207 27 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 122 216 2 13 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 122 216 (accept_3_4 25 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 122 216 2 12 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 122 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 23 122 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 122 216 2 11 61 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 122 216
  (Polychromatic418967fa.accept_10_1_2_6_1_638 21 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 122 216 2 10 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 122 216 (accept_3_4 19 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 122 216 2 9 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 122 216 (Polychromatic418967fa.accept_11_6_1_7_1_1315 17 122 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 122 216 2 8 61 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 122 216
  (Polychromatic418967fa.accept_17_15_3_12_1_9179 15 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 14 122 216 2 7 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 13 122 216 (accept_3_4 13 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 122 216 2 6 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 122 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 11 122 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 122 216 2 5 61 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 122 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 9 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 122 216 2 4 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 122 216 (accept_3_4 7 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 122
  216 2 3 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  122 216 (Polychromatic418967fa.accept_22_5_12_18_1_12803 5 122 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 122 216 2 2 61 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 122 216 (Polychromatic418967fa.accept_13_3_5_8_1_1099 3 122 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 122 216 2 1 61 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 122 216 (accept_3_4 1 122 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 122
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 96 121
  216 (Eq.refl Bool.true) (allA_succ_of_accept 95 121 216 (accept_3_5 95 121 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 94 121 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 94 121 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 121 216 (Polychromatic418967fa.accept_15_3_1_6_1_206
  93 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 121 216 (accept_3_5 92
  121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 121 216
  (Polychromatic418967fa.accept_17_6_2_12_1_1992 91 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 90 121 216 (Polychromatic418967fa.accept_13_12_4_8_1_1120 90 121 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 121 216 (accept_3_5 89 121 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 121 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 88 121 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 121 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 87
  121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 121 216 (accept_3_5 86
  121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 121 216
  (Polychromatic418967fa.accept_7_1_2_6_1_55 85 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 121 216 (Polychromatic418967fa.accept_15_9_1_6_1_657 84 121 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 121 216 (accept_3_5 83 121 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 121 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 82 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 121 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 81 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 121 216 (accept_3_5 80 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 121 216 (Polychromatic418967fa.accept_16_15_9_8_1_2440 79 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 121 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 78 121 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 121 216 (accept_3_5 77 121 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 121 216 (Polychromatic418967fa.accept_13_11_4_8_1_1098 76 121 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 121 216
  (Polychromatic418967fa.accept_10_5_1_6_1_672 75 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 121 216 (accept_3_5 74 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 121 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 73 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 121 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 72 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 121 216 (accept_3_5 71 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 121 216 (Polychromatic418967fa.accept_15_10_1_6_1_3033 70 121
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 121 216
  (Polychromatic418967fa.accept_15_9_1_6_1_657 69 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 121 216 (accept_3_5 68 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 121 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 67 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 121 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 66 121 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 121 216 (accept_3_5 65 121 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 121 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 64 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 121 216
  (Polychromatic418967fa.accept_13_11_4_8_1_1098 63 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 121 216 (accept_3_5 62 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 121 216 (Polychromatic418967fa.accept_13_9_4_8_1_1752 61 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 121 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 60 121 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 121 216 (accept_3_5 59 121 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 121 216 (Polychromatic418967fa.accept_17_7_2_12_1_1069 58 121 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 121 216
  (Polychromatic418967fa.accept_7_1_2_6_1_55 57 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 121 216 (accept_3_5 56 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 121 216 (Polychromatic418967fa.accept_10_5_1_6_1_672 55 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 121 216 (Polychromatic418967fa.accept_15_9_1_6_1_657 54 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 121 216 (accept_3_5 53 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 121 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 52 121 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 121 216
  (Polychromatic418967fa.accept_13_12_4_8_1_1120 51 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 121 216 (accept_3_5 50 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 121 216 (Polychromatic418967fa.accept_13_10_4_8_1_2570 49 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 121 216 (Polychromatic418967fa.accept_13_9_4_8_1_1752 48 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 121 216 (accept_3_5 47 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 121 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 46 121 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 121 216
  (Polychromatic418967fa.accept_7_3_2_6_1_56 45 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 121 216 (accept_3_5 44 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 121 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 43 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 121 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 42 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 121 216 (accept_3_5 41 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 121 216 (Polychromatic418967fa.accept_15_10_1_6_1_3033 40 121
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 121 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 39 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 121 216 (accept_3_5 38 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 121 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 37 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 121 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 36 121 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 121 216 (accept_3_5 35 121 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 121 216 (Polychromatic418967fa.accept_21_13_16_6_1_8248 34 121 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 121 216
  (Polychromatic418967fa.accept_15_3_1_6_1_206 33 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 121 216 (accept_3_5 32 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 121 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 31 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 121 216 (Polychromatic418967fa.accept_21_9_16_6_1_5134 30 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 121 216 (accept_3_5 29 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 121 216 (Polychromatic418967fa.accept_16_12_9_8_1_2508 28 121
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 121 216
  (Polychromatic418967fa.accept_10_7_1_6_1_673 27 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 121 216 (accept_3_5 26 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 121 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 25 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 121 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 24 121 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 121 216 (accept_3_5 23 121 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 121 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 22 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 121 216
  (Polychromatic418967fa.accept_17_4_2_12_1_6554 21 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 121 216 (accept_3_5 20 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 121 216 (Polychromatic418967fa.accept_23_19_6_9_1_12802 19 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 121 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 18 121 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 121 216 (accept_3_5 17 121 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 121 216 (Polychromatic418967fa.accept_22_16_11_18_1_12801 16 121 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 121 216
  (Polychromatic418967fa.accept_7_1_2_6_1_55 15 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 121 216 (accept_3_5 14 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 121 216 (Polychromatic418967fa.accept_21_13_16_6_1_8248 13 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 121 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 12 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 121 216 (accept_3_5 11 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 121 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 10 121 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 121 216
  (Polychromatic418967fa.accept_13_9_4_8_1_1752 9 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 121 216 (accept_3_5 8 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  121 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 7 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 121 216 (Polychromatic418967fa.accept_17_6_2_12_1_1992 6 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 121 216 (accept_3_5 5 121 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 121 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 4 121 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 121 216
  (Polychromatic418967fa.accept_7_3_2_6_1_56 3 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 121 216 (accept_3_5 2 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  121 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 1 121 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 121
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 97 120
  216 (Eq.refl Bool.true) (allA_succ_of_gcd 96 120 216 24 4 5 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 120 216 (Polychromatic418967fa.accept_21_11_15_6_1_3667 95 120
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 120 216 2 47 60 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 93 120 216 3 31 40 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 92 120 216 4 23 30
  54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 120 216
  (Polychromatic418967fa.accept_11_3_10_7_1_129 91 120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 120 216 6 15 20 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 120 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 89 120 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 120 216 8 11 15 27 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 120 216 3 29 40 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 120 216 2 43 60 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 120 216
  (Polychromatic418967fa.accept_13_7_3_8_1_1750 85 120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 120 216 12 7 10 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 120 216 (Polychromatic418967fa.accept_13_5_3_8_1_1117 83 120 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 120 216 2 41 60 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 120 216 3 27 40 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 120 216 8 10 15 27
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 120 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 79 120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 120 216 6 13 20 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 120 216 (Polychromatic418967fa.accept_14_7_8_6_1_1164 77 120 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 120 216 4 19 30 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 120 216 3 25 40 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 120 216 2 37 60 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 120 216
  (Polychromatic418967fa.accept_19_16_6_7_1_4425 73 120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 120 216 24 3 5 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 120 216 (Polychromatic418967fa.accept_19_14_6_7_1_7223 71 120 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 120 216 2 35 60 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 120 216 3 23 40 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 120 216 4 17 30 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 120 216
  (Polychromatic418967fa.accept_17_16_1_12_1_6584 67 120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 66 120 216 6 11 20 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 65 120 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 65 120 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 120 216 8 8 15 27 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 120 216 3 21 40 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 120 216 2 31 60 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 120 216
  (Polychromatic418967fa.accept_7_5_1_6_1_163 61 120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 120 216 12 5 10 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 120 216 (Polychromatic418967fa.accept_13_7_3_8_1_1750 59 120 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 120 216 2 29 60 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 120 216 3 19 40 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 120 216 8 7 15 27 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 120 216
  (Polychromatic418967fa.accept_21_13_15_6_1_3556 55 120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 54 120 216 6 9 20 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 53 120 216 (Polychromatic418967fa.accept_21_11_15_6_1_3667 53 120 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 120 216 4 13 30 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 120 216 3 17 40 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 120 216 2 25 60
  108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 120 216
  (Polychromatic418967fa.accept_14_7_8_6_1_1164 49 120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 120 216 24 2 5 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 120 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 47 120 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 120 216 2 23 60 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 120 216 3 15 40 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 120 216 4 11 30 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 120 216
  (Polychromatic418967fa.accept_19_5_6_7_1_10003 43 120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 120 216 6 7 20 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 120 216 (Polychromatic418967fa.accept_19_3_6_7_1_10044 41 120 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 120 216 8 5 15 27 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 120 216 3 13 40 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 120 216 2 19 60 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 120 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 37 120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 120 216 12 3 10 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 120 216 (Polychromatic418967fa.accept_13_9_3_8_1_573 35 120 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 120 216 2 17 60 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 120 216 3 11 40 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 120 216 8 4 15 27 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 120 216
  (Polychromatic418967fa.accept_13_5_3_8_1_1117 31 120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 120 216 6 5 20 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 120 216 (Polychromatic418967fa.accept_21_8_15_6_1_8247 29 120 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 120 216 4 7 30 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 120 216 3 9 40 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 120 216 2 13 60 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 120 216
  (Polychromatic418967fa.accept_11_3_10_7_1_129 25 120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 120 216 24 1 5 9 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 120 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 23 120 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 120 216 2 11 60 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 120 216 3 7 40 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 120 216 4 5 30 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 120 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 19
  120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 120 216 6 3 20 36 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 120 216
  (Polychromatic418967fa.accept_21_17_15_6_1_3557 17 120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 16 120 216 8 2 15 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 15 120 216 3 5 40 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_gcd 14 120 216 2 7 60 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 120 216 (Polychromatic418967fa.accept_17_13_1_12_1_7893 13 120
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 120 216 12 1 10 18 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 120 216
  (Polychromatic418967fa.accept_13_11_3_8_1_1786 11 120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 120 216 2 5 60 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 9 120 216 3 3 40 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 8 120 216 8 1 15 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 7 120 216 (Polychromatic418967fa.accept_13_7_3_8_1_1750 7 120 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 120 216 6 1 20 36 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 120 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 5
  120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 120 216 4 1 30 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 120 216 3 1 40 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 120 216 2 1 60 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 120 216
  (Polychromatic418967fa.accept_19_1_6_7_1_2019 1 120 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 120 216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 98 119 216 (Eq.refl Bool.true) (allA_succ_of_accept 97 119 216 (accept_3_4 97 119 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 119 216 (Polychromatic418967fa.accept_21_12_14_6_1_8214 96 119 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 119 216
  (Polychromatic418967fa.accept_10_5_9_6_1_697 95 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 119 216 (accept_3_4 94 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 119 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 93 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 119 216 (Polychromatic418967fa.accept_14_8_7_6_1_1159 92 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 119 216 (accept_3_4 91 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 119 216 (Polychromatic418967fa.accept_11_2_9_7_1_124 90 119
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 119 216
  (Polychromatic418967fa.accept_16_9_7_8_1_1588 89 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 119 216 (accept_3_4 88 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 119 216 (Polychromatic418967fa.accept_21_3_14_6_1_11325 87 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 119 216 (Polychromatic418967fa.accept_19_10_5_7_1_10007 86 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 119 216 (accept_3_4 85 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 119 216 (Polychromatic418967fa.accept_13_6_2_8_1_1782 84 119
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 119 216
  (Polychromatic418967fa.accept_10_3_9_6_1_94 83 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 119 216 (accept_3_4 82 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 119 216 (Polychromatic418967fa.accept_16_1_7_8_1_3422 81 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 119 216 (Polychromatic418967fa.accept_15_5_14_6_1_5120 80 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 119 216 (accept_3_4 79 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 119 216 (Polychromatic418967fa.accept_14_8_7_6_1_1159 78 119
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 119 216
  (Polychromatic418967fa.accept_20_17_19_16_1_6996 77 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 119 216 (accept_3_4 76 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 119 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 75 119 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 119 216 (Polychromatic418967fa.accept_19_17_5_7_1_5896 74 119
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 119 216 (accept_3_4 73 119
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 119 216
  (Polychromatic418967fa.accept_13_7_2_8_1_1746 72 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 119 216 (Polychromatic418967fa.accept_11_5_9_7_1_411 71 119 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 119 216 (accept_3_4 70 119 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 119 216 (Polychromatic418967fa.accept_14_13_7_6_1_3525 69 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 119 216
  (Polychromatic418967fa.accept_11_2_9_7_1_124 68 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 119 216 (accept_3_4 67 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 119 216 (Polychromatic418967fa.accept_19_9_5_7_1_5853 66 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 119 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 65 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 119 216 (accept_3_4 64 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 119 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 63 119 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 119 216
  (Polychromatic418967fa.accept_13_10_2_8_1_2603 62 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 119 216 (accept_3_4 61 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 119 216 (Polychromatic418967fa.accept_11_5_9_7_1_411 60 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 119 216 (Polychromatic418967fa.accept_13_7_2_8_1_1746 59 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 119 216 (accept_3_4 58 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 119 216 (Polychromatic418967fa.accept_11_2_9_7_1_124 57 119
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 119 216
  (Polychromatic418967fa.accept_25_6_19_16_1_12800 56 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 119 216 (accept_3_4 55 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 119 216 (Polychromatic418967fa.accept_15_9_14_6_1_3004 54 119 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 119 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 53 119 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 119 216 (accept_3_4 52 119 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 119 216
  (Polychromatic418967fa.accept_19_13_5_7_1_12705 51 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 119 216 (Polychromatic418967fa.accept_14_8_7_6_1_1159 50 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 119 216 (accept_3_4 49 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 119 216 (Polychromatic418967fa.accept_19_10_5_7_1_10007 48 119
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 119 216
  (Polychromatic418967fa.accept_16_15_7_8_1_8189 47 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 119 216 (accept_3_4 46 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 119 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 45 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 119 216 (Polychromatic418967fa.accept_16_12_7_8_1_1589 44 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 119 216 (accept_3_4 43 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 119 216 (Polychromatic418967fa.accept_22_20_9_18_1_8087 42 119
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 119 216
  (Polychromatic418967fa.accept_14_13_7_6_1_3525 41 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 119 216 (accept_3_4 40 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 119 216 (Polychromatic418967fa.accept_15_9_14_6_1_3004 39 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 119 216 (Polychromatic418967fa.accept_11_5_9_7_1_411 38 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 119 216 (accept_3_4 37 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 119 216 (Polychromatic418967fa.accept_13_10_2_8_1_2603 36 119
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 119 216
  (Polychromatic418967fa.accept_10_5_9_6_1_697 35 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 119 216 (accept_3_4 34 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 119 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 33 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 119 216 (Polychromatic418967fa.accept_13_6_2_8_1_1782 32 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 119 216 (accept_3_4 31 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 119 216 (Polychromatic418967fa.accept_20_10_19_16_1_8521 30
  119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 119 216
  (Polychromatic418967fa.accept_14_1_7_6_1_3604 29 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 119 216 (accept_3_4 28 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 119 216 (Polychromatic418967fa.accept_11_5_9_7_1_411 27 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 119 216 (Polychromatic418967fa.accept_25_1_19_16_1_12799 26 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 119 216 (accept_3_4 25 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 119 216 (Polychromatic418967fa.accept_11_2_9_7_1_124 24 119
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 119 216
  (Polychromatic418967fa.accept_10_3_9_6_1_94 23 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 119 216 (accept_3_4 22 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 119 216 (Polychromatic418967fa.accept_19_2_5_7_1_10021 21 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 119 216 (Polychromatic418967fa.accept_13_7_2_8_1_1746 20 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 119 216 (accept_3_4 19 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 119 216 (Polychromatic418967fa.accept_21_18_14_6_1_8278 18 119
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 119 216
  (Polychromatic418967fa.accept_16_1_7_8_1_3422 17 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 119 216 (accept_3_4 16 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 119 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 15 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 119 216 (Polychromatic418967fa.accept_28_14_7_20_1_12798 14 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 119 216 (accept_3_4 13 119 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 119 216 (Polychromatic418967fa.accept_16_12_7_8_1_1589 12 119
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 119 216
  (Polychromatic418967fa.accept_21_11_14_6_1_8311 11 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 119 216 (accept_3_4 10 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 119 216 (Polychromatic418967fa.accept_15_9_14_6_1_3004 9 119 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 119 216 (Polychromatic418967fa.accept_14_8_7_6_1_1159 8 119 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 119 216 (accept_3_4 7 119 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 119 216 (Polychromatic418967fa.accept_13_6_2_8_1_1782
  6 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 119 216
  (Polychromatic418967fa.accept_10_5_9_6_1_697 5 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 119 216 (accept_3_4 4 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  119 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 3 119 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 119 216 (Polychromatic418967fa.accept_11_2_9_7_1_124 2 119 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 119 216 (accept_3_4 1 119 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 119
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 99
  118 216 (Eq.refl Bool.true) (allA_succ_of_gcd 98 118 216 2 49 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 118 216 (Polychromatic418967fa.accept_13_6_1_8_1_1116 97 118
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 118 216 2 48 59 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 118 216 (accept_3_5 95
  118 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 118 216 2 47 59 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 118 216
  (Polychromatic418967fa.accept_10_3_8_6_1_326 93 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 118 216 2 46 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 118 216 (Polychromatic418967fa.accept_20_11_18_16_1_1559 91 118 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 118 216 2 45 59 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 118 216 (accept_3_5 89 118 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 118 216 2 44 59 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 118 216
  (Polychromatic418967fa.accept_13_9_1_8_1_1742 87 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 118 216 2 43 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 118 216 (Polychromatic418967fa.accept_13_7_1_8_1_1778 85 118 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 118 216 2 42 59 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 118 216 (accept_3_5 83 118 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 118 216 2 41 59 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 118 216
  (Polychromatic418967fa.accept_11_4_8_7_1_819 81 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 118 216 2 40 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 118 216 (Polychromatic418967fa.accept_15_4_13_6_1_642 79 118 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 118 216 2 39 59 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 118 216 (accept_3_5 77 118 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 118 216 2 38 59 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 118 216
  (Polychromatic418967fa.accept_20_15_18_16_1_5441 75 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 74 118 216 2 37 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 73 118 216 (Polychromatic418967fa.accept_10_3_8_6_1_326 73 118 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 118 216 2 36 59 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 118 216 (accept_3_5 71 118 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 118 216 2 35 59 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 118 216
  (Polychromatic418967fa.accept_17_1_16_12_1_5298 69 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 68 118 216 2 34 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 67 118 216 (Polychromatic418967fa.accept_15_7_13_6_1_696 67 118 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 118 216 2 33 59 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 118 216 (accept_3_5 65 118 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 118 216 2 32 59 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 118 216
  (Polychromatic418967fa.accept_10_3_8_6_1_326 63 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 118 216 2 31 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 118 216 (Polychromatic418967fa.accept_13_9_1_8_1_1742 61 118 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 118 216 2 30 59 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 118 216 (accept_3_5 59 118 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 118 216 2 29 59 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 118 216
  (Polychromatic418967fa.accept_13_5_1_8_1_1115 57 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 118 216 2 28 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 118 216 (Polychromatic418967fa.accept_20_15_18_16_1_5441 55 118 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 118 216 2 27 59 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 118 216 (accept_3_5 53 118 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 118 216 2 26 59 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 118 216
  (Polychromatic418967fa.accept_13_12_1_8_1_1779 51 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 118 216 2 25 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 118 216 (Polychromatic418967fa.accept_15_4_13_6_1_642 49 118 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 118 216 2 24 59 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 118 216 (accept_3_5 47 118 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 118 216 2 23 59 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 118 216
  (Polychromatic418967fa.accept_13_6_1_8_1_1116 45 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 118 216 2 22 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 118 216 (Polychromatic418967fa.accept_10_3_8_6_1_326 43 118 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 118 216 2 21 59 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 118 216 (accept_3_5 41 118 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 118 216 2 20 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 118 216 (Polychromatic418967fa.accept_19_1_4_7_1_2018
  39 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 118 216 2 19 59 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 118 216
  (Polychromatic418967fa.accept_11_4_8_7_1_819 37 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 118 216 2 18 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 118 216 (accept_3_5 35 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 118 216 2 17 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 118 216 (Polychromatic418967fa.accept_10_3_8_6_1_326 33 118 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 118 216 2 16 59 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 118 216
  (Polychromatic418967fa.accept_13_5_1_8_1_1115 31 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 118 216 2 15 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 118 216 (accept_3_5 29 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 118 216 2 14 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 27 118 216 (Polychromatic418967fa.accept_25_2_18_16_1_12797 27 118 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 118 216 2 13 59 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 118 216
  (Polychromatic418967fa.accept_13_12_1_8_1_1779 25 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 118 216 2 12 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 118 216 (accept_3_5 23 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 118 216 2 11 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 118 216 (Polychromatic418967fa.accept_19_2_4_7_1_10048 21 118 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 118 216 2 10 59 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 118 216
  (Polychromatic418967fa.accept_13_6_1_8_1_1116 19 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 118 216 2 9 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 118 216 (accept_3_5 17 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 118 216 2 8 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 15 118 216 (Polychromatic418967fa.accept_11_4_8_7_1_819 15 118 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 118 216 2 7 59 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 118 216
  (Polychromatic418967fa.accept_10_3_8_6_1_326 13 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 118 216 2 6 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 118 216 (accept_3_5 11 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 118 216 2 5 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 118 216 (Polychromatic418967fa.accept_13_9_1_8_1_1742 9 118 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 118 216 2 4 59 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 118 216
  (Polychromatic418967fa.accept_13_7_1_8_1_1778 7 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 118 216 2 3 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 118 216 (accept_3_5 5 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 118
  216 2 2 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3
  118 216 (Polychromatic418967fa.accept_10_3_8_6_1_326 3 118 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 2 118 216 2 1 59 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 1 118 216 (Polychromatic418967fa.accept_17_1_16_12_1_5298 1 118 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 118
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 100
  117 216 (Eq.refl Bool.true) (allA_succ_of_gcd 99 117 216 9 11 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 117 216 (Polychromatic418967fa.accept_21_14_12_6_1_8222 98 117
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 117 216
  (Polychromatic418967fa.accept_14_13_5_6_1_2747 97 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 117 216 3 32 39 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 117 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 95 117 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 117 216
  (Polychromatic418967fa.accept_21_10_12_6_1_5124 94 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 93 117 216 3 31 39 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 92 117 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 92 117 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 117 216
  (Polychromatic418967fa.accept_10_1_7_6_1_91 91 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 117 216 9 10 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 117 216 (Polychromatic418967fa.accept_19_13_3_7_1_4423 89 117 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 117 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 88 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 117 216 3 29 39 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 117 216 (Polychromatic418967fa.accept_17_1_15_12_1_7907 86 117 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 117 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 85 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 117 216 3 28 39 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 117 216 (Polychromatic418967fa.accept_10_3_7_6_1_659 83 117 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 117 216
  (Polychromatic418967fa.accept_15_7_12_6_1_1327 82 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 117 216 9 9 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 80 117 216 (Polychromatic418967fa.accept_15_5_12_6_1_639 80 117 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 117 216 (Polychromatic418967fa.accept_20_19_17_16_1_2732 79
  117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 117 216 3 26 39 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 117 216
  (Polychromatic418967fa.accept_15_2_12_6_1_3063 77 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 117 216 (Polychromatic418967fa.accept_16_12_5_8_1_2492 76 117 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 75 117 216 3 25 39 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 74 117 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 74
  117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 117 216
  (Polychromatic418967fa.accept_10_3_7_6_1_659 73 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 117 216 9 8 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 117 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 71 117 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 117 216 (Polychromatic418967fa.accept_15_10_12_6_1_3000 70 117
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 117 216 3 23 39 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 117 216
  (Polychromatic418967fa.accept_16_4_5_8_1_2425 68 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 117 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 67 117 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 117 216 3 22 39 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 117 216 (Polychromatic418967fa.accept_15_5_12_6_1_639
  65 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 117 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 64 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 117 216 9 7 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 62 117 216 (Polychromatic418967fa.accept_15_2_12_6_1_3063 62 117 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 117 216 (Polychromatic418967fa.accept_10_1_7_6_1_91 61 117 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 117 216 3 20 39 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 117 216
  (Polychromatic418967fa.accept_16_11_5_8_1_2427 59 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 117 216 (Polychromatic418967fa.accept_21_16_12_6_1_8274 58 117 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 117 216 3 19 39 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 117 216
  (Polychromatic418967fa.accept_21_14_12_6_1_8222 56 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 117 216 (Polychromatic418967fa.accept_14_13_5_6_1_2747 55 117 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 117 216 9 6 13 24 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 117 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 53 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 117 216 (Polychromatic418967fa.accept_15_7_12_6_1_1327 52 117 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 117 216 3 17 39 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 117 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 50
  117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 117 216
  (Polychromatic418967fa.accept_21_7_12_6_1_3624 49 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 117 216 3 16 39 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 117 216 (Polychromatic418967fa.accept_15_2_12_6_1_3063 47 117 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 117 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 46 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 117 216 9 5 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 44 117 216 (Polychromatic418967fa.accept_16_12_5_8_1_2492 44 117 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 117 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 43 117 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 117 216 3 14 39 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 117 216
  (Polychromatic418967fa.accept_10_1_7_6_1_91 41 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 117 216 (Polychromatic418967fa.accept_15_10_12_6_1_3000 40 117 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 117 216 3 13 39 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 117 216
  (Polychromatic418967fa.accept_21_17_12_6_1_12761 38 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 117 216 (Polychromatic418967fa.accept_15_7_12_6_1_1327 37 117 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 117 216 9 4 13 24 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 117 216
  (Polychromatic418967fa.accept_15_5_12_6_1_639 35 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 117 216 (Polychromatic418967fa.accept_19_15_3_7_1_5875 34 117 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 117 216 3 11 39 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 117 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 32
  117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 117 216
  (Polychromatic418967fa.accept_10_1_7_6_1_91 31 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 117 216 3 10 39 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 117 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 29 117 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 117 216
  (Polychromatic418967fa.accept_16_12_5_8_1_2492 28 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 117 216 9 3 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 117 216 (Polychromatic418967fa.accept_20_6_17_16_1_8470 26 117 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 117 216 (Polychromatic418967fa.accept_7_4_5_6_1_344
  25 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 117 216 3 8 39 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 117 216
  (Polychromatic418967fa.accept_10_3_7_6_1_659 23 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 117 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 22 117 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 117 216 3 7 39 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 117 216 (Polychromatic418967fa.accept_15_5_12_6_1_639
  20 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 117 216
  (Polychromatic418967fa.accept_16_3_5_8_1_4543 19 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 117 216 9 2 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 117 216 (Polychromatic418967fa.accept_15_2_12_6_1_3063 17 117 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 117 216 (Polychromatic418967fa.accept_21_16_12_6_1_8274 16 117
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 117 216 3 5 39 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 117 216
  (Polychromatic418967fa.accept_17_14_15_12_1_1921 14 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 117 216 (Polychromatic418967fa.accept_10_3_7_6_1_659 13 117 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 117 216 3 4 39 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 117 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 11 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 117 216 (Polychromatic418967fa.accept_15_10_12_6_1_3000 10 117 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 117 216 9 1 13 24 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 117 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 8
  117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 117 216
  (Polychromatic418967fa.accept_15_7_12_6_1_1327 7 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 117 216 3 2 39 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 117 216 (Polychromatic418967fa.accept_15_5_12_6_1_639 5 117 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 117 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 4 117 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 3 117 216 3 1 39 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 2 117 216
  (Polychromatic418967fa.accept_15_2_12_6_1_3063 2 117 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 117 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 1 117 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 117
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  101 116 216 (Eq.refl Bool.true) (allA_succ_of_gcd 100 116 216 4 25 29 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 116 216 (Polychromatic418967fa.accept_15_9_11_6_1_637
  99 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 116 216 2 49 58 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 116 216
  (accept_3_4 97 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 116 216 4 24 29 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 116 216
  (Polychromatic418967fa.accept_13_4_12_8_1_197 95 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 116 216 2 47 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 116 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 93 116 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 116 216 4 23 29 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 116 216 (accept_3_4 91 116 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 116 216 2 45 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 116 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 89
  116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 116 216 4 22 29 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 116 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 87 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 116 216 2 43 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 116 216 (accept_3_4 85 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 116 216 4 21 29 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 116 216 (Polychromatic418967fa.accept_13_5_12_8_1_198 83 116 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 116 216 2 41 58 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 116 216
  (Polychromatic418967fa.accept_16_1_4_8_1_3434 81 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 116 216 4 20 29 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 116 216 (accept_3_4 79 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 116 216 2 39 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 116 216 (Polychromatic418967fa.accept_15_2_11_6_1_2135 77 116 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 116 216 4 19 29 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 116 216
  (Polychromatic418967fa.accept_7_5_4_6_1_167 75 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 116 216 2 37 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 116 216 (accept_3_4 73 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 116 216 4 18 29 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 116 216 (Polychromatic418967fa.accept_16_7_4_8_1_2487 71 116 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 116 216 2 35 58 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 116 216
  (Polychromatic418967fa.accept_13_4_12_8_1_197 69 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 116 216 4 17 29 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 116 216 (accept_3_4 67 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 116 216 2 33 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 116 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 65 116 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 116 216 4 16 29 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 116 216
  (Polychromatic418967fa.accept_15_3_11_6_1_3083 63 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 116 216 2 31 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 116 216 (accept_3_4 61 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 116 216 4 15 29 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 116 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 59 116 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 116 216 2 29 58 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 116 216
  (Polychromatic418967fa.accept_13_5_12_8_1_198 57 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 116 216 4 14 29 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 116 216 (accept_3_4 55 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 116 216 2 27 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 116 216 (Polychromatic418967fa.accept_13_1_12_8_1_1818 53 116 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 116 216 4 13 29 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 116 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 51 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 116 216 2 25 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 116 216 (accept_3_4 49 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 116 216 4 12 29 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 116 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 47 116 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 116 216 2 23 58 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 116 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 45 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 116 216 4 11 29 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 116 216 (accept_3_4 43 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 116 216 2 21 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 116 216 (Polychromatic418967fa.accept_16_9_4_8_1_2533 41 116 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 116 216 4 10 29 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 116 216
  (Polychromatic418967fa.accept_15_9_11_6_1_637 39 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 116 216 2 19 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 116 216 (accept_3_4 37 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 116 216 4 9 29 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 116 216 (Polychromatic418967fa.accept_13_9_12_8_1_570 35 116 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 116 216 2 17 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 116 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 33
  116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 116 216 4 8 29 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 116 216 (accept_3_4 31
  116 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 116 216 2 15 58 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 116 216
  (Polychromatic418967fa.accept_16_13_4_8_1_4557 29 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 116 216 4 7 29 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 27 116 216 (Polychromatic418967fa.accept_13_1_12_8_1_1818 27 116 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 116 216 2 13 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 116 216 (accept_3_4 25 116 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 24 116 216 4 6 29 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 116 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 23 116 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 116 216 2 11 58 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 116 216
  (Polychromatic418967fa.accept_16_5_4_8_1_1560 21 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 116 216 4 5 29 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 19 116 216 (accept_3_4 19 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18
  116 216 2 9 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 116 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 17 116 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 116 216 4 4 29 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 116 216 (Polychromatic418967fa.accept_16_15_4_8_1_1562
  15 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 116 216 2 7 58 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 116 216
  (accept_3_4 13 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 116 216 4 3 29 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 116 216
  (Polychromatic418967fa.accept_16_11_4_8_1_3435 11 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 116 216 2 5 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 116 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 9 116 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 116 216 4 2 29 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 116 216 (accept_3_4 7 116 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 6 116 216 2 3 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 116 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 5 116 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 116 216 4 1 29 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 116 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 3 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 116 216 2 1 58 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 116 216 (accept_3_4 1 116 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 116
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  102 115 216 (Eq.refl Bool.true) (allA_succ_of_accept 101 115 216 (accept_3_5 101 115 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 115 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 100 115 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 115 216 (Polychromatic418967fa.accept_10_9_5_6_1_691
  99 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 115 216 (accept_3_5 98
  115 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 115 216
  (Polychromatic418967fa.accept_11_9_5_7_1_815 97 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 96 115 216 (Polychromatic418967fa.accept_17_11_13_12_1_1968 96 115 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 115 216 (accept_3_5 95 115 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 115 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 94 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 115 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 93 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 115 216 (accept_3_5 92 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 115 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 91 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 115 216 (Polychromatic418967fa.accept_20_10_15_16_1_6994 90 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 115 216 (accept_3_5 89 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 115 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 88 115 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 115 216
  (Polychromatic418967fa.accept_13_9_11_8_1_195 87 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 115 216 (accept_3_5 86 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 115 216 (Polychromatic418967fa.accept_16_5_3_8_1_4555 85 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 115 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 84 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 115 216 (accept_3_5 83 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 115 216 (Polychromatic418967fa.accept_13_4_11_8_1_1768 82 115
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 115 216
  (Polychromatic418967fa.accept_7_4_3_6_1_340 81 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 115 216 (accept_3_5 80 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 115 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 79 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 115 216 (Polychromatic418967fa.accept_15_3_10_6_1_632 78 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 115 216 (accept_3_5 77 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 115 216 (Polychromatic418967fa.accept_15_1_10_6_1_631 76 115
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 115 216
  (Polychromatic418967fa.accept_11_9_5_7_1_815 75 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 115 216 (accept_3_5 74 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 115 216 (Polychromatic418967fa.accept_28_17_3_20_1_12796 73 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 115 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 72 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 115 216 (accept_3_5 71 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 115 216 (Polychromatic418967fa.accept_19_13_1_7_1_5906 70 115
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 115 216
  (Polychromatic418967fa.accept_10_9_5_6_1_691 69 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 115 216 (accept_3_5 68 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 115 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 67 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 115 216 (Polychromatic418967fa.accept_13_1_11_8_1_2562 66 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 115 216 (accept_3_5 65 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 115 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 64 115
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 115 216
  (Polychromatic418967fa.accept_15_3_10_6_1_632 63 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 115 216 (accept_3_5 62 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 115 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 61 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 115 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 60 115 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 115 216 (accept_3_5 59 115 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 115 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 58 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 115 216
  (Polychromatic418967fa.accept_15_12_10_6_1_2134 57 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 115 216 (accept_3_5 56 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 115 216 (Polychromatic418967fa.accept_13_3_11_8_1_1094 55 115 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 115 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 54 115
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 115 216 (accept_3_5 53 115
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 115 216
  (Polychromatic418967fa.accept_14_10_3_6_1_2728 52 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 115 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 51 115 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 115 216 (accept_3_5 50 115 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 115 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 49 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 115 216
  (Polychromatic418967fa.accept_13_9_11_8_1_195 48 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 115 216 (accept_3_5 47 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 115 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 46 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 115 216 (Polychromatic418967fa.accept_13_6_11_8_1_1111 45 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 115 216 (accept_3_5 44 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 115 216 (Polychromatic418967fa.accept_13_4_11_8_1_1768 43 115
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 115 216
  (Polychromatic418967fa.accept_11_9_5_7_1_815 42 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 115 216 (accept_3_5 41 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 115 216 (Polychromatic418967fa.accept_13_1_11_8_1_2562 40 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 115 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 39 115 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 115 216 (accept_3_5 38 115 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 115 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 37 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 115 216
  (Polychromatic418967fa.accept_13_10_11_8_1_1770 36 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 115 216 (accept_3_5 35 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 115 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 34 115 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 115 216 (Polychromatic418967fa.accept_15_3_10_6_1_632 33 115
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 115 216 (accept_3_5 32 115
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 115 216
  (Polychromatic418967fa.accept_10_1_5_6_1_649 31 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 115 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 30 115 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 115 216 (accept_3_5 29 115 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 115 216 (Polychromatic418967fa.accept_16_12_3_8_1_5729 28 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 115 216
  (Polychromatic418967fa.accept_13_1_11_8_1_2562 27 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 115 216 (accept_3_5 26 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 115 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 25 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 115 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 24 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 115 216 (accept_3_5 23 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 115 216 (Polychromatic418967fa.accept_13_9_11_8_1_195 22 115
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 115 216
  (Polychromatic418967fa.accept_10_1_5_6_1_649 21 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 115 216 (accept_3_5 20 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 115 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 19 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 115 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 18 115 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 115 216 (accept_3_5 17 115 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 115 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 16 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 115 216
  (Polychromatic418967fa.accept_21_15_10_6_1_11306 15 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 115 216 (accept_3_5 14 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 115 216 (Polychromatic418967fa.accept_16_13_3_8_1_2422 13 115 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 115 216 (Polychromatic418967fa.accept_15_12_10_6_1_2134 12 115
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 115 216 (accept_3_5 11 115
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 115 216
  (Polychromatic418967fa.accept_13_10_11_8_1_1770 10 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 115 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 9 115 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 115 216 (accept_3_5 8 115 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 115 216 (Polychromatic418967fa.accept_25_7_15_16_1_12795 7 115 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 115 216
  (Polychromatic418967fa.accept_13_6_11_8_1_1111 6 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 115 216 (accept_3_5 5 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  115 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 4 115 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 115 216 (Polychromatic418967fa.accept_13_3_11_8_1_1094 3 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 115 216 (accept_3_5 2 115 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 115 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 1 115 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 115
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  103 114 216 (Eq.refl Bool.true) (allA_succ_of_gcd 102 114 216 6 17 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 114 216 (Polychromatic418967fa.accept_7_3_2_6_1_56
  101 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 114 216 2 50 57 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 99 114 216 3 33 38
  72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 98 114 216 2 49
  57 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 114 216
  (Polychromatic418967fa.accept_21_13_9_6_1_1190 97 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 114 216 6 16 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 114 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 95 114 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 114 216 2 47 57 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 93 114 216 3 31 38 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 92 114 216 2 46 57 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 114 216
  (Polychromatic418967fa.accept_11_3_4_7_1_114 91 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 114 216 6 15 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 114 216 (Polychromatic418967fa.accept_13_11_10_8_1_1804 89 114 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 114 216 2 44 57 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 114 216 3 29 38 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 114 216 2 43 57 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 114 216
  (Polychromatic418967fa.accept_7_1_2_6_1_55 85 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 114 216 6 14 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 114 216 (Polychromatic418967fa.accept_13_5_10_8_1_1127 83 114 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 114 216 2 41 57 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 114 216 3 27 38 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 114 216 2 40 57 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 114 216
  (Polychromatic418967fa.accept_15_4_9_6_1_627 79 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 114 216 6 13 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 114 216 (Polychromatic418967fa.accept_13_12_10_8_1_3343 77 114 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 114 216 2 38 57 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 114 216 3 25 38 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 114 216 2 37 57 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 114 216
  (Polychromatic418967fa.accept_7_3_2_6_1_56 73 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 114 216 6 12 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 114 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 71 114 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 114 216 2 35 57 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 114 216 3 23 38 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 114 216 2 34 57 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 114 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 67 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 114 216 6 11 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 114 216 (Polychromatic418967fa.accept_10_5_4_6_1_319 65 114 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 114 216 2 32 57 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 114 216 3 21 38 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 114 216 2 31 57 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 114 216
  (Polychromatic418967fa.accept_15_1_9_6_1_1323 61 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 114 216 6 10 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 114 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 59 114 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 114 216 2 29 57 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 114 216 3 19 38 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 114 216 2 28 57 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 114 216
  (Polychromatic418967fa.accept_10_5_4_6_1_319 55 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 114 216 6 9 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 114 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 53 114 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 114 216 2 26 57 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 114 216 3 17 38 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 114 216 2 25 57 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 114 216
  (Polychromatic418967fa.accept_15_4_9_6_1_627 49 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 114 216 6 8 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 114 216 (Polychromatic418967fa.accept_11_3_4_7_1_114 47 114 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 114 216 2 23 57 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 114 216 3 15 38 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 114 216 2 22 57 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 114 216
  (Polychromatic418967fa.accept_7_1_2_6_1_55 43 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 114 216 6 7 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 114 216 (Polychromatic418967fa.accept_11_8_4_7_1_1303 41 114 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 114 216 2 20 57 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 114 216 3 13 38 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 114 216 2 19 57 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 114 216
  (Polychromatic418967fa.accept_13_11_10_8_1_1804 37 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 36 114 216 6 6 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 35 114 216 (Polychromatic418967fa.accept_10_5_4_6_1_319 35 114 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 114 216 2 17 57 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 114 216 3 11 38 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 114 216 2 16 57 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 114 216
  (Polychromatic418967fa.accept_7_3_2_6_1_56 31 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 114 216 6 5 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 114 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 29 114 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 114 216 2 14 57 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 114 216 3 9 38 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 114 216 2 13 57 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 114 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 25 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 114 216 6 4 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 114 216 (Polychromatic418967fa.accept_21_2_9_6_1_9809 23 114 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 114 216 2 11 57 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 114 216 3 7 38 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 114 216 2 10 57 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 114 216
  (Polychromatic418967fa.accept_11_8_4_7_1_1303 19 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 114 216 6 3 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 114 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 17 114 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 114 216 2 8 57 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 114 216 3 5 38 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 114 216 2 7 57 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 114 216
  (Polychromatic418967fa.accept_21_13_9_6_1_1190 13 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 114 216 6 2 19 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 114 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 11 114 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 114 216 2 5 57 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 114 216 3 3 38 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 114 216 2 4 57 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 114 216 (Polychromatic418967fa.accept_13_7_10_8_1_567 7
  114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 114 216 6 1 19 36 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 114 216
  (Polychromatic418967fa.accept_10_5_4_6_1_319 5 114 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 4 114 216 2 2 57 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 3 114 216 3 1 38 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 2 114 216 2 1 57 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 114 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 1 114 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 114
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  104 113 216 (Eq.refl Bool.true) (allA_succ_of_accept 103 113 216 (accept_3_4 103 113 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 113 216 (Polychromatic418967fa.accept_13_11_9_8_1_1125 102 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 113 216
  (Polychromatic418967fa.accept_17_16_11_12_1_2008 101 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 113 216 (accept_3_4 100 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 113 216 (Polychromatic418967fa.accept_10_9_3_6_1_686 99 113 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 113 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 98 113
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 113 216 (accept_3_4 97 113
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 113 216
  (Polychromatic418967fa.accept_7_5_1_6_1_163 96 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 113 216 (Polychromatic418967fa.accept_13_4_9_8_1_1736 95 113 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 113 216 (accept_3_4 94 113 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 113 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 93 113 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 113 216 (Polychromatic418967fa.accept_11_4_3_7_1_828
  92 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 113 216 (accept_3_4 91
  113 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 113 216
  (Polychromatic418967fa.accept_13_12_9_8_1_2595 90 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 113 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 89 113 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 113 216 (accept_3_4 88 113 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 113 216 (Polychromatic418967fa.accept_10_7_3_6_1_644 87 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 113 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 86 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 113 216 (accept_3_4 85 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 113 216 (Polychromatic418967fa.accept_16_4_1_8_1_835 84 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 113 216 (Polychromatic418967fa.accept_20_3_13_16_1_641 83 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 113 216 (accept_3_4 82 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 113 216 (Polychromatic418967fa.accept_11_4_3_7_1_828 81 113
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 113 216
  (Polychromatic418967fa.accept_23_11_21_9_1_11205 80 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 113 216 (accept_3_4 79 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 113 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 78 113 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 113 216 (Polychromatic418967fa.accept_10_7_3_6_1_644 77 113
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 113 216 (accept_3_4 76 113
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 113 216
  (Polychromatic418967fa.accept_7_5_1_6_1_163 75 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 113 216 (Polychromatic418967fa.accept_15_14_8_6_1_2133 74 113 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 113 216 (accept_3_4 73 113 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 113 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 72 113 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 113 216 (Polychromatic418967fa.accept_16_7_1_8_1_5796
  71 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 113 216 (accept_3_4 70
  113 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 113 216
  (Polychromatic418967fa.accept_10_9_3_6_1_686 69 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 113 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 68 113 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 113 216 (accept_3_4 67 113 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 113 216 (Polychromatic418967fa.accept_13_1_9_8_1_1734 66 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 113 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 65 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 113 216 (accept_3_4 64 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 113 216 (Polychromatic418967fa.accept_13_11_9_8_1_1125 63 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 113 216 (Polychromatic418967fa.accept_15_2_8_6_1_1340 62 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 113 216 (accept_3_4 61 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 113 216 (Polychromatic418967fa.accept_16_12_1_8_1_5767 60 113
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 113 216
  (Polychromatic418967fa.accept_10_9_3_6_1_686 59 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 113 216 (accept_3_4 58 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 113 216 (Polychromatic418967fa.accept_10_7_3_6_1_644 57 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 113 216 (Polychromatic418967fa.accept_13_4_9_8_1_1736 56 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 113 216 (accept_3_4 55 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 113 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 54 113 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 113 216
  (Polychromatic418967fa.accept_13_1_9_8_1_1734 53 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 113 216 (accept_3_4 52 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 113 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 51 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 113 216 (Polychromatic418967fa.accept_13_11_9_8_1_1125 50 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 113 216 (accept_3_4 49 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 113 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 48 113
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 113 216
  (Polychromatic418967fa.accept_7_5_1_6_1_163 47 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 113 216 (accept_3_4 46 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 113 216 (Polychromatic418967fa.accept_21_3_8_6_1_11345 45 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 113 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 44 113 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 113 216 (accept_3_4 43 113 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 113 216 (Polychromatic418967fa.accept_13_3_9_8_1_4202 42 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 113 216
  (Polychromatic418967fa.accept_16_9_1_8_1_5766 41 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 113 216 (accept_3_4 40 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 113 216 (Polychromatic418967fa.accept_10_9_3_6_1_686 39 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 113 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 38 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 113 216 (accept_3_4 37 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 113 216 (Polychromatic418967fa.accept_16_4_1_8_1_835 36 113
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 113 216
  (Polychromatic418967fa.accept_14_7_1_6_1_3514 35 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 113 216 (accept_3_4 34 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 113 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 33 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 113 216 (Polychromatic418967fa.accept_11_10_3_7_1_2564 32 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 113 216 (accept_3_4 31 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 113 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 30 113 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 113 216
  (Polychromatic418967fa.accept_10_9_3_6_1_686 29 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 113 216 (accept_3_4 28 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 113 216 (Polychromatic418967fa.accept_10_7_3_6_1_644 27 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 113 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 26 113 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 113 216 (accept_3_4 25 113 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 113 216 (Polychromatic418967fa.accept_13_11_9_8_1_1125 24 113 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 113 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 23 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 113 216 (accept_3_4 22 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 113 216 (Polychromatic418967fa.accept_11_10_3_7_1_2564 21 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 113 216 (Polychromatic418967fa.accept_13_7_9_8_1_188 20 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 113 216 (accept_3_4 19 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 113 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 18 113
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 113 216
  (Polychromatic418967fa.accept_10_7_3_6_1_644 17 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 113 216 (accept_3_4 16 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 113 216 (Polychromatic418967fa.accept_11_4_3_7_1_828 15 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 113 216 (Polychromatic418967fa.accept_13_1_9_8_1_1734 14 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 113 216 (accept_3_4 13 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 113 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 12 113 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 113 216
  (Polychromatic418967fa.accept_13_11_9_8_1_1125 11 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 113 216 (accept_3_4 10 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  113 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 9 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 113 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 8 113 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 113 216 (accept_3_4 7 113 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 113 216 (Polychromatic418967fa.accept_17_6_11_12_1_4107 6 113 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 113 216
  (Polychromatic418967fa.accept_7_5_1_6_1_163 5 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 113 216 (accept_3_4 4 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  113 216 (Polychromatic418967fa.accept_13_3_9_8_1_4202 3 113 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 113 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 2 113 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 113 216 (accept_3_4 1 113 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 113
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 105 112 216 (Eq.refl Bool.true) (allA_succ_of_gcd 104 112 216 8 13 14 27 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 112 216
  (Polychromatic418967fa.accept_15_13_7_6_1_682 103 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 112 216 2 51 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 112 216 (accept_3_5 101 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 112 216 4 25 28 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 112 216 (Polychromatic418967fa.accept_25_24_12_16_1_12794 99 112 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 112 216 2 49 56 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 112 216
  (Polychromatic418967fa.accept_11_9_2_7_1_1298 97 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 112 216 8 12 14 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 112 216 (accept_3_5 95 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 112 216 2 47 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 112 216 (Polychromatic418967fa.accept_17_8_10_12_1_5335 93 112 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 112 216 4 23 28 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 112 216
  (Polychromatic418967fa.accept_10_1_2_6_1_638 91 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 112 216 2 45 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 112 216 (accept_3_5 89 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 112 216 8 11 14 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 112 216 (Polychromatic418967fa.accept_15_12_7_6_1_4013 87 112 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 112 216 2 43 56 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 112 216
  (Polychromatic418967fa.accept_19_9_17_7_1_12793 85 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 84 112 216 4 21 28 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 83 112 216 (accept_3_5 83 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 112 216 2 41 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 112 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 81 112 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 112 216 8 10 14 27 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 112 216
  (Polychromatic418967fa.accept_21_16_7_6_1_6687 79 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 112 216 2 39 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 112 216 (accept_3_5 77 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 112 216 4 19 28 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 112 216 (Polychromatic418967fa.accept_11_9_2_7_1_1298 75 112 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 112 216 2 37 56 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 112 216
  (Polychromatic418967fa.accept_15_13_7_6_1_682 73 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 112 216 8 9 14 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 112 216 (accept_3_5 71 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70
  112 216 2 35 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 69 112 216 (Polychromatic418967fa.accept_31_7_19_30_1_12792 69 112 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 112 216 4 17 28 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 112 216
  (Polychromatic418967fa.accept_19_10_17_7_1_12725 67 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 66 112 216 2 33 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 65 112 216 (accept_3_5 65 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 112 216 8 8 14 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 63 112 216 (Polychromatic418967fa.accept_30_3_22_6_1_12791 63 112 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 112 216 2 31 56 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 112 216
  (Polychromatic418967fa.accept_10_1_2_6_1_638 61 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 112 216 4 15 28 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 112 216 (accept_3_5 59 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 112 216 2 29 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 112 216 (Polychromatic418967fa.accept_15_12_7_6_1_4013 57 112 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 112 216 8 7 14 27 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 112 216
  (Polychromatic418967fa.accept_21_13_7_6_1_3656 55 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 112 216 2 27 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 112 216 (accept_3_5 53 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 112 216 4 13 28 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 112 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 51 112 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 112 216 2 25 56 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 112 216
  (Polychromatic418967fa.accept_22_5_2_18_1_4720 49 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 112 216 8 6 14 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 112 216 (accept_3_5 47 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46
  112 216 2 23 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 45 112 216 (Polychromatic418967fa.accept_21_3_7_6_1_8299 45 112 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 112 216 4 11 28 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 112 216 (Polychromatic418967fa.accept_15_13_7_6_1_682
  43 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 112 216 2 21 56 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 112 216
  (accept_3_5 41 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 112 216 8 5 14 27 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 112 216
  (Polychromatic418967fa.accept_17_5_10_12_1_6545 39 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 38 112 216 2 19 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 37 112 216 (Polychromatic418967fa.accept_19_18_17_7_1_8699 37 112 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 112 216 4 9 28 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 112 216 (accept_3_5 35
  112 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 112 216 2 17 56 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 112 216
  (Polychromatic418967fa.accept_21_12_7_6_1_3607 33 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 112 216 8 4 14 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 31 112 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 31 112 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 30 112 216 2 15 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 29 112 216 (accept_3_5 29 112 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 28 112 216 4 7 28 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 112 216 (Polychromatic418967fa.accept_15_12_7_6_1_4013 27 112
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 112 216 2 13 56 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 112 216
  (Polychromatic418967fa.accept_17_8_10_12_1_5335 25 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 24 112 216 8 3 14 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 23 112 216 (accept_3_5 23 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 112 216 2 11 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 112 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 21 112 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 112 216 4 5 28 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 112 216
  (Polychromatic418967fa.accept_17_2_10_12_1_7915 19 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 18 112 216 2 9 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 17 112 216 (accept_3_5 17 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 112 216 8 2 14 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 15 112 216 (Polychromatic418967fa.accept_19_15_17_7_1_8734 15 112 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 112 216 2 7 56 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 112 216
  (Polychromatic418967fa.accept_15_13_7_6_1_682 13 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 112 216 4 3 28 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 112 216 (accept_3_5 11 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10
  112 216 2 5 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 9 112 216 (Polychromatic418967fa.accept_11_9_2_7_1_1298 9 112 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 112 216 8 1 14 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 112 216 (Polychromatic418967fa.accept_22_7_2_18_1_12758 7 112
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 112 216 2 3 56 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 112 216 (accept_3_5 5
  112 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 112 216 4 1 28 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3 112 216
  (Polychromatic418967fa.accept_21_3_7_6_1_8299 3 112 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 2 112 216 2 1 56 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 1 112 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 1 112 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 112
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 106 111 216 (Eq.refl Bool.true) (allA_succ_of_gcd 105 111 216 3 35 37 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 104 111 216
  (Polychromatic418967fa.accept_19_9_16_7_1_1056 104 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 111 216 (Polychromatic418967fa.accept_13_12_7_8_1_1104 103 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 111 216 3 34 37 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 111 216
  (Polychromatic418967fa.accept_13_10_7_8_1_1794 101 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 111 216 (Polychromatic418967fa.accept_13_9_7_8_1_1122 100 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 99 111 216 3 33 37 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 111 216
  (Polychromatic418967fa.accept_20_18_11_16_1_6973 98 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 97 111 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 97 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 111 216 3 32 37 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 111 216
  (Polychromatic418967fa.accept_10_5_1_6_1_672 95 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 111 216 (Polychromatic418967fa.accept_11_6_1_7_1_1315 94 111 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 93 111 216 3 31 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 92 111 216 (Polychromatic418967fa.accept_10_2_1_6_1_634
  92 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 111 216
  (Polychromatic418967fa.accept_14_7_13_6_1_1177 91 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 111 216 3 30 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 111 216 (Polychromatic418967fa.accept_14_5_13_6_1_3574 89 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 111 216
  (Polychromatic418967fa.accept_13_10_7_8_1_1794 88 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 87 111 216 3 29 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 86 111 216 (Polychromatic418967fa.accept_19_10_16_7_1_10039 86 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 111 216
  (Polychromatic418967fa.accept_10_5_1_6_1_672 85 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 111 216 3 28 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 111 216 (Polychromatic418967fa.accept_11_6_1_7_1_1315 83 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 111 216
  (Polychromatic418967fa.accept_10_2_1_6_1_634 82 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 81 111 216 3 27 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 80 111 216 (Polychromatic418967fa.accept_13_2_7_8_1_4221 80 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 111 216
  (Polychromatic418967fa.accept_13_1_7_8_1_1796 79 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 111 216 3 26 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 111 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 77 111 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 111 216
  (Polychromatic418967fa.accept_16_12_15_8_1_4586 76 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 75 111 216 3 25 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 74 111 216 (Polychromatic418967fa.accept_13_9_7_8_1_1122 74 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 111 216
  (Polychromatic418967fa.accept_16_9_15_8_1_3425 73 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 111 216 3 24 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 111 216 (Polychromatic418967fa.accept_16_7_15_8_1_278 71 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 111 216
  (Polychromatic418967fa.accept_25_20_11_16_1_12790 70 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 69 111 216 3 23 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 68 111 216 (Polychromatic418967fa.accept_13_3_7_8_1_4192 68 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 111 216
  (Polychromatic418967fa.accept_10_7_1_6_1_673 67 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 111 216 3 22 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 111 216 (Polychromatic418967fa.accept_10_5_1_6_1_672 65 111 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 111 216
  (Polychromatic418967fa.accept_13_12_7_8_1_1104 64 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 111 216 3 21 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 111 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 62 111 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 111 216 (Polychromatic418967fa.accept_11_6_1_7_1_1315
  61 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 111 216 3 20 37 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 111 216
  (Polychromatic418967fa.accept_19_2_16_7_1_11424 59 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 111 216 (Polychromatic418967fa.accept_20_18_11_16_1_6973 58 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 111 216 3 19 37 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 111 216
  (Polychromatic418967fa.accept_17_5_9_12_1_9156 56 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 111 216 (Polychromatic418967fa.accept_10_5_1_6_1_672 55 111 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 111 216 3 18 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 111 216 (Polychromatic418967fa.accept_13_1_7_8_1_1796
  53 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 111 216
  (Polychromatic418967fa.accept_10_2_1_6_1_634 52 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 51 111 216 3 17 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 50 111 216 (Polychromatic418967fa.accept_11_6_1_7_1_1315 50 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 111 216
  (Polychromatic418967fa.accept_13_10_7_8_1_1794 49 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 111 216 3 16 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 111 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 47 111 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 111 216
  (Polychromatic418967fa.accept_19_8_16_7_1_8716 46 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 111 216 3 15 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 111 216 (Polychromatic418967fa.accept_16_12_15_8_1_4586 44 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 111 216
  (Polychromatic418967fa.accept_25_18_11_16_1_12789 43 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 42 111 216 3 14 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 41 111 216 (Polychromatic418967fa.accept_13_2_7_8_1_4221 41 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 111 216
  (Polychromatic418967fa.accept_13_1_7_8_1_1796 40 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 39 111 216 3 13 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 38 111 216 (Polychromatic418967fa.accept_13_12_7_8_1_1104 38 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 111 216
  (Polychromatic418967fa.accept_10_7_1_6_1_673 37 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 111 216 3 12 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 111 216 (Polychromatic418967fa.accept_10_5_1_6_1_672 35 111 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 111 216
  (Polychromatic418967fa.accept_28_6_27_20_1_12788 34 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 33 111 216 3 11 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 32 111 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 32 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 111 216
  (Polychromatic418967fa.accept_17_14_9_12_1_5350 31 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 30 111 216 3 10 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 111 216 (Polychromatic418967fa.accept_13_3_7_8_1_4192 29 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 111 216
  (Polychromatic418967fa.accept_11_6_1_7_1_1315 28 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 111 216 3 9 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 111 216 (Polychromatic418967fa.accept_14_12_13_6_1_1140 26 111 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 111 216 (Polychromatic418967fa.accept_10_5_1_6_1_672
  25 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 24 111 216 3 8 37 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 23 111 216
  (Polychromatic418967fa.accept_13_10_7_8_1_1794 23 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 111 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 22 111 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 111 216 3 7 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 111 216 (Polychromatic418967fa.accept_16_4_15_8_1_2413
  20 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 111 216
  (Polychromatic418967fa.accept_14_5_13_6_1_3574 19 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 111 216 3 6 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 111 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 17 111 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 111 216 (Polychromatic418967fa.accept_13_3_7_8_1_4192 16 111
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 15 111 216 3 5 37 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 14 111 216
  (Polychromatic418967fa.accept_13_1_7_8_1_1796 14 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 111 216 (Polychromatic418967fa.accept_22_13_1_18_1_3260 13 111 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 111 216 3 4 37 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 111 216
  (Polychromatic418967fa.accept_22_11_1_18_1_12787 11 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 111 216 (Polychromatic418967fa.accept_13_10_7_8_1_1794 10 111 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 111 216 3 3 37 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 111 216
  (Polychromatic418967fa.accept_19_8_16_7_1_8716 8 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 111 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 7 111 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 111 216 3 2 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 111 216 (Polychromatic418967fa.accept_10_5_1_6_1_672 5 111 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 111 216
  (Polychromatic418967fa.accept_16_4_15_8_1_2413 4 111 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 111 216 3 1 37 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 111 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 2 111 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 111 216 (Polychromatic418967fa.accept_13_1_7_8_1_1796 1 111 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 111
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 107 110 216 (Eq.refl Bool.true) (allA_succ_of_gcd 106 110 216 2 53 55 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 110 216
  (Polychromatic418967fa.accept_13_1_6_8_1_208 105 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 110 216 2 52 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 110 216 (accept_3_4 103 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 110 216 2 51 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 110 216 (Polychromatic418967fa.accept_15_11_5_6_1_669 101 110 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 110 216 2 50 55 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 110 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 99 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 110 216 2 49 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 110 216 (accept_3_4 97 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 110 216 2 48 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 110 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 95 110 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 110 216 2 47 55 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 110 216
  (Polychromatic418967fa.accept_13_2_6_8_1_1092 93 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 110 216 2 46 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 110 216 (accept_3_4 91 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 110 216 2 45 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 110 216 (Polychromatic418967fa.accept_13_11_6_8_1_1121 89 110 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 110 216 2 44 55 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 110 216
  (Polychromatic418967fa.accept_15_12_5_6_1_2148 87 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 110 216 2 43 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 110 216 (accept_3_4 85 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 110 216 2 42 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 110 216 (Polychromatic418967fa.accept_14_13_12_6_1_2735 83 110 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 110 216 2 41 55 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 110 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 81 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 110 216 2 40 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 110 216 (accept_3_4 79 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 110 216 2 39 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 110 216 (Polychromatic418967fa.accept_23_8_18_9_1_12786 77 110 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 110 216 2 38 55 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 110 216
  (Polychromatic418967fa.accept_19_18_15_7_1_11442 75 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 74 110 216 2 37 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 73 110 216 (accept_3_4 73 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 110 216 2 36 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 110 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 71 110 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 110 216 2 35 55 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 110 216
  (Polychromatic418967fa.accept_14_13_12_6_1_2735 69 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 68 110 216 2 34 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 67 110 216 (accept_3_4 67 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 110 216 2 33 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 110 216 (Polychromatic418967fa.accept_19_8_15_7_1_323 65 110 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 110 216 2 32 55 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 110 216
  (Polychromatic418967fa.accept_13_11_6_8_1_1121 63 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 110 216 2 31 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 110 216 (accept_3_4 61 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 110 216 2 30 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 110 216 (Polychromatic418967fa.accept_15_14_5_6_1_6168 59 110 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 110 216 2 29 55 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 110 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 57 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 110 216 2 28 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 110 216 (accept_3_4 55 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 110 216 2 27 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 110 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 53 110 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 110 216 2 26 55 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 110 216
  (Polychromatic418967fa.accept_19_13_15_7_1_5843 51 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 50 110 216 2 25 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 49 110 216 (accept_3_4 49 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 110 216 2 24 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 110 216 (Polychromatic418967fa.accept_23_1_18_9_1_12785 47 110 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 110 216 2 23 55 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 110 216
  (Polychromatic418967fa.accept_20_5_10_16_1_9890 45 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 44 110 216 2 22 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 43 110 216 (accept_3_4 43 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 110 216 2 21 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 110 216 (Polychromatic418967fa.accept_13_2_6_8_1_1092 41 110 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 110 216 2 20 55 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 110 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 39 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 110 216 2 19 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 110 216 (accept_3_4 37 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 110 216 2 18 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 110 216 (Polychromatic418967fa.accept_20_15_10_16_1_8506 35 110 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 110 216 2 17 55 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 110 216
  (Polychromatic418967fa.accept_15_3_5_6_1_4005 33 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 110 216 2 16 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 110 216 (accept_3_4 31 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 110 216 2 15 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 110 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 29 110 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 110 216 2 14 55 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 110 216
  (Polychromatic418967fa.accept_13_1_6_8_1_208 27 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 110 216 2 13 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 110 216 (accept_3_4 25 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 110 216 2 12 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 110 216 (Polychromatic418967fa.accept_25_23_10_16_1_12784 23 110 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 110 216 2 11 55 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 110 216
  (Polychromatic418967fa.accept_17_4_8_12_1_9165 21 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 110 216 2 10 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 110 216 (accept_3_4 19 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 110 216 2 9 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 110 216 (Polychromatic418967fa.accept_19_17_15_7_1_10030 17 110 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 110 216 2 8 55 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 110 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 15 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 110 216 2 7 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 110 216 (accept_3_4 13 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 110 216 2 6 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 110 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 11 110 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 110 216 2 5 55 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 110 216
  (Polychromatic418967fa.accept_20_9_10_16_1_8454 9 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 110 216 2 4 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 110 216 (accept_3_4 7 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 110
  216 2 3 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  110 216 (Polychromatic418967fa.accept_17_5_8_12_1_6609 5 110 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 110 216 2 2 55 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 110 216 (Polychromatic418967fa.accept_15_3_5_6_1_4005 3 110 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 110 216 2 1 55 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 110 216 (accept_3_4 1 110 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 110
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 108 109 216 (Eq.refl Bool.true) (allA_succ_of_accept 107 109 216 (accept_3_5 107 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 109 216 (Polychromatic418967fa.accept_17_4_7_12_1_6556 106
  109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 109 216
  (Polychromatic418967fa.accept_10_5_9_6_1_697 105 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 109 216 (accept_3_5 104 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 109 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 103 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 109 216 (Polychromatic418967fa.accept_11_3_10_7_1_129 102 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 109 216 (accept_3_5 101 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 109 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 100 109
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 109 216
  (Polychromatic418967fa.accept_15_9_4_6_1_3075 99 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 109 216 (accept_3_5 98 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 109 216 (Polychromatic418967fa.accept_19_2_14_7_1_12783 97 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 109 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 96 109 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 109 216 (accept_3_5 95 109 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 109 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 94 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 109 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 93 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 109 216 (accept_3_5 92 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 109 216 (Polychromatic418967fa.accept_11_3_10_7_1_129 91 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 109 216 (Polychromatic418967fa.accept_13_12_5_8_1_1101 90 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 109 216 (accept_3_5 89 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 109 216 (Polychromatic418967fa.accept_13_10_5_8_1_2555 88 109
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 109 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 87 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 109 216 (accept_3_5 86 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 109 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 85 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 109 216 (Polychromatic418967fa.accept_15_9_4_6_1_3075 84 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 109 216 (accept_3_5 83 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 109 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 82 109 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 109 216
  (Polychromatic418967fa.accept_13_3_5_8_1_1099 81 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 109 216 (accept_3_5 80 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 109 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 79 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 109 216 (Polychromatic418967fa.accept_19_2_14_7_1_12783 78 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 109 216 (accept_3_5 77 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 109 216 (Polychromatic418967fa.accept_16_12_13_8_1_2409 76 109
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 109 216
  (Polychromatic418967fa.accept_7_5_4_6_1_167 75 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 109 216 (accept_3_5 74 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 109 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 73 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 109 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 72 109 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 109 216 (accept_3_5 71 109 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 109 216 (Polychromatic418967fa.accept_15_10_4_6_1_2129 70 109 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 109 216
  (Polychromatic418967fa.accept_11_3_10_7_1_129 69 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 109 216 (accept_3_5 68 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 109 216 (Polychromatic418967fa.accept_16_3_13_8_1_1594 67 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 109 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 66 109 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 109 216 (accept_3_5 65 109 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 109 216 (Polychromatic418967fa.accept_13_12_5_8_1_1101 64 109 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 109 216
  (Polychromatic418967fa.accept_10_3_9_6_1_94 63 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 109 216 (accept_3_5 62 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 109 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 61 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 109 216 (Polychromatic418967fa.accept_16_12_13_8_1_2409 60 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 109 216 (accept_3_5 59 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 109 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 58 109 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 109 216
  (Polychromatic418967fa.accept_21_15_4_6_1_11286 57 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 109 216 (accept_3_5 56 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 109 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 55 109 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 109 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 54 109 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 109 216 (accept_3_5 53 109 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 109 216 (Polychromatic418967fa.accept_7_3_4_6_1_329
  52 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 109 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 51 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 109 216 (accept_3_5 50 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 109 216 (Polychromatic418967fa.accept_13_10_5_8_1_2555 49 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 109 216 (Polychromatic418967fa.accept_19_10_14_7_1_11440 48 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 109 216 (accept_3_5 47 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 109 216 (Polychromatic418967fa.accept_19_8_14_7_1_10047 46 109
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 109 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 45 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 109 216 (accept_3_5 44 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 109 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 43 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 109 216 (Polychromatic418967fa.accept_13_3_5_8_1_1099 42 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 109 216 (accept_3_5 41 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 109 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 40 109 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 109 216
  (Polychromatic418967fa.accept_15_9_4_6_1_3075 39 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 109 216 (accept_3_5 38 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 109 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 37 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 109 216 (Polychromatic418967fa.accept_11_3_10_7_1_129 36 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 109 216 (accept_3_5 35 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 109 216 (Polychromatic418967fa.accept_19_15_14_7_1_2044 34 109
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 109 216
  (Polychromatic418967fa.accept_7_5_4_6_1_167 33 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 109 216 (accept_3_5 32 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 109 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 31 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 109 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 30 109 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 109 216 (accept_3_5 29 109 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 109 216 (Polychromatic418967fa.accept_15_13_4_6_1_3046 28 109 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 109 216
  (Polychromatic418967fa.accept_13_1_5_8_1_207 27 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 109 216 (accept_3_5 26 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 109 216 (Polychromatic418967fa.accept_10_5_9_6_1_697 25 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 109 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 24 109 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 109 216 (accept_3_5 23 109 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 109 216 (Polychromatic418967fa.accept_17_5_7_12_1_1951 22 109 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 109 216
  (Polychromatic418967fa.accept_16_5_13_8_1_2454 21 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 109 216 (accept_3_5 20 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 109 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 19 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 109 216 (Polychromatic418967fa.accept_19_18_14_7_1_5864 18 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 109 216 (accept_3_5 17 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 109 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 16 109 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 109 216
  (Polychromatic418967fa.accept_10_5_9_6_1_697 15 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 109 216 (accept_3_5 14 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 109 216 (Polychromatic418967fa.accept_10_3_9_6_1_94 13 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 109 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 12 109 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 109 216 (accept_3_5 11 109 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 109 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 10 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 109 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 9 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 109 216 (accept_3_5 8 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  109 216 (Polychromatic418967fa.accept_20_7_9_16_1_11410 7 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 109 216 (Polychromatic418967fa.accept_19_6_14_7_1_5902 6 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 109 216 (accept_3_5 5 109 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 109 216 (Polychromatic418967fa.accept_16_4_13_8_1_3424 4 109
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 109 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 3 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 109 216 (accept_3_5 2 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  109 216 (Polychromatic418967fa.accept_13_1_5_8_1_207 1 109 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 109
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 108 216 (allA_succ_of_accept 107 108 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 107 108 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 108 216 2 53 54 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 105 108 216 3 35 36 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 104 108 216 4 26 27 54
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 108 216
  (Polychromatic418967fa.accept_10_3_8_6_1_326 103 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 108 216 6 17 18 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 108 216 (Polychromatic418967fa.accept_11_2_9_7_1_124 101 108 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 108 216 4 25 27 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 99 108 216 9 11 12 24 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 98 108 216 2 49 54 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 108 216
  (Polychromatic418967fa.accept_16_1_12_8_1_2405 97 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 108 216 12 8 9 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 95 108 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 95 108 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 108 216 2 47 54 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 93 108 216 3 31 36 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 92 108 216 4 23 27 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 108 216
  (Polychromatic418967fa.accept_15_1_3_6_1_621 91 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 108 216 18 5 6 12 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 89 108 216 (Polychromatic418967fa.accept_13_11_4_8_1_1098 89 108 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 108 216 4 22 27 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 108 216 3 29 36 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 108 216 2 43 54 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 108 216
  (Polychromatic418967fa.accept_15_10_3_6_1_3042 85 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 108 216 12 7 9 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 83 108 216 (Polychromatic418967fa.accept_10_3_8_6_1_326 83 108 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 108 216 2 41 54 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 108 216 27 3 4 8 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 108 216 4 20 27 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 108 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 79 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 108 216 6 13 18 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 108 216 (Polychromatic418967fa.accept_13_12_4_8_1_1120 77 108 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 108 216 4 19 27 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 108 216 3 25 36 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 108 216 2 37 54 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 108 216
  (Polychromatic418967fa.accept_10_3_8_6_1_326 73 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 108 216 36 2 3 6 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 108 216 (Polychromatic418967fa.accept_11_5_9_7_1_411 71 108 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 108 216 2 35 54 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 108 216 3 23 36 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 108 216 4 17 27 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 108 216
  (Polychromatic418967fa.accept_7_4_3_6_1_340 67 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 108 216 6 11 18 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 108 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 65 108 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 108 216 4 16 27 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 108 216 9 7 12 24 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 108 216 2 31 54 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 108 216
  (Polychromatic418967fa.accept_13_9_4_8_1_1752 61 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 108 216 12 5 9 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 59 108 216 (Polychromatic418967fa.accept_14_3_10_6_1_1136 59 108 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 108 216 2 29 54 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 108 216 3 19 36 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 108 216 4 14 27 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 108 216
  (Polychromatic418967fa.accept_15_10_3_6_1_3042 55 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 108 216 54 1 2 4 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 108 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 53 108 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 108 216 4 13 27 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 108 216 3 17 36 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 108 216 2 25 54 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 108 216
  (Polychromatic418967fa.accept_11_5_9_7_1_411 49 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 108 216 12 4 9 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 47 108 216 (Polychromatic418967fa.accept_16_15_12_8_1_4585 47 108 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 108 216 2 23 54 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 108 216 9 5 12 24 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 108 216 4 11 27 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 108 216
  (Polychromatic418967fa.accept_10_3_8_6_1_326 43 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 108 216 6 7 18 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 108 216 (Polychromatic418967fa.accept_15_11_3_6_1_1306 41 108 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 108 216 4 10 27 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 108 216 3 13 36 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 108 216 2 19 54 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 108 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 37 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 108 216 36 1 3 6 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 108 216 (Polychromatic418967fa.accept_11_2_9_7_1_124 35 108 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 108 216 2 17 54 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 108 216 3 11 36 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 108 216 4 8 27 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 108 216
  (Polychromatic418967fa.accept_14_3_10_6_1_1136 31 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 108 216 6 5 18 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 108 216 (Polychromatic418967fa.accept_16_13_12_8_1_2451 29 108 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 108 216 4 7 27 54 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 108 216 27 1 4 8 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 108 216 2 13 54 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 108 216
  (Polychromatic418967fa.accept_7_4_3_6_1_340 25 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 108 216 12 2 9 18 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 108 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 23 108 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 108 216 2 11 54 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 108 216 3 7 36 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 108 216 4 5 27 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 108 216 (Polychromatic418967fa.accept_16_3_12_8_1_808
  19 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 108 216 18 1 6 12
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 108 216
  (Polychromatic418967fa.accept_14_3_10_6_1_1136 17 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 108 216 4 4 27 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 15 108 216 3 5 36 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_gcd 14 108 216 2 7 54 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 108 216 (Polychromatic418967fa.accept_10_3_8_6_1_326 13 108 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 12 108 216 12 1 9 18 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 108 216
  (Polychromatic418967fa.accept_7_4_3_6_1_340 11 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 108 216 2 5 54 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 9 108 216 9 1 12 24 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_gcd 8 108 216 4 2 27 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 7 108 216 (Polychromatic418967fa.accept_16_7_12_8_1_2450 7 108 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 108 216 6 1 18 36 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 108 216 (Polychromatic418967fa.accept_11_5_9_7_1_411 5
  108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 108 216 4 1 27 54 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 108 216 3 1 36 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 108 216 2 1 54 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 108 216
  (Polychromatic418967fa.accept_15_1_3_6_1_621 1 108 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 108
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 107 216 (allA_succ_of_accept 106 107 216 (accept_3_4 106 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 105 107 216 (Polychromatic418967fa.accept_30_15_17_6_1_12782 105 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 107 216
  (Polychromatic418967fa.accept_21_20_2_6_1_8260 104 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 107 216 (accept_3_4 103 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 102 107 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 102 107 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 107 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 101 107
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 107 216 (accept_3_4 100 107
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 107 216
  (Polychromatic418967fa.accept_7_1_2_6_1_55 99 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 107 216 (Polychromatic418967fa.accept_13_7_3_8_1_1750 98 107 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 107 216 (accept_3_4 97 107 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 107 216 (Polychromatic418967fa.accept_13_5_3_8_1_1117 96 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 107 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 95 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 107 216 (accept_3_4 94 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 107 216 (Polychromatic418967fa.accept_10_3_7_6_1_659 93 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 107 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 92 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 107 216 (accept_3_4 91 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 107 216 (Polychromatic418967fa.accept_19_14_12_7_1_10027 90 107 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 107 216
  (Polychromatic418967fa.accept_13_11_3_8_1_1786 89 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 107 216 (accept_3_4 88 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 107 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 87 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 107 216 (Polychromatic418967fa.accept_15_11_2_6_1_3010 86 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 107 216 (accept_3_4 85 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 107 216 (Polychromatic418967fa.accept_16_4_11_8_1_1574 84 107
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 107 216
  (Polychromatic418967fa.accept_10_3_7_6_1_659 83 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 107 216 (accept_3_4 82 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 107 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 81 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 107 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 80 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 107 216 (accept_3_4 79 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 107 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 78 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 107 216
  (Polychromatic418967fa.accept_16_13_11_8_1_2449 77 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 107 216 (accept_3_4 76 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 107 216 (Polychromatic418967fa.accept_17_7_5_12_1_1997 75 107 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 107 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 74 107 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 107 216 (accept_3_4 73 107 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 107 216 (Polychromatic418967fa.accept_13_7_3_8_1_1750
  72 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 107 216
  (Polychromatic418967fa.accept_7_1_2_6_1_55 71 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 107 216 (accept_3_4 70 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 107 216 (Polychromatic418967fa.accept_16_5_11_8_1_3431 69 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 107 216 (Polychromatic418967fa.accept_15_8_2_6_1_2125 68 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 107 216 (accept_3_4 67 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 107 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 66 107 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 107 216
  (Polychromatic418967fa.accept_19_8_12_7_1_11458 65 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 107 216 (accept_3_4 64 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 107 216 (Polychromatic418967fa.accept_10_3_7_6_1_659 63 107 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 107 216 (Polychromatic418967fa.accept_19_5_12_7_1_4416 62 107
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 107 216 (accept_3_4 61 107
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 107 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 60 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 107 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 59 107 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 107 216 (accept_3_4 58 107 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 107 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 57 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 107 216
  (Polychromatic418967fa.accept_15_11_2_6_1_3010 56 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 107 216 (accept_3_4 55 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 107 216 (Polychromatic418967fa.accept_19_16_12_7_1_8712 54 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 107 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 53 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 107 216 (accept_3_4 52 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 107 216 (Polychromatic418967fa.accept_10_1_7_6_1_91 51 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 107 216
  (Polychromatic418967fa.accept_7_1_2_6_1_55 50 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 107 216 (accept_3_4 49 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 107 216 (Polychromatic418967fa.accept_11_4_8_7_1_819 48 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 107 216 (Polychromatic418967fa.accept_22_3_19_18_1_12781 47 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 107 216 (accept_3_4 46 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 107 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 45 107 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 107 216
  (Polychromatic418967fa.accept_13_5_3_8_1_1117 44 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 107 216 (accept_3_4 43 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 107 216 (Polychromatic418967fa.accept_15_12_2_6_1_2127 42 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 107 216 (Polychromatic418967fa.accept_10_1_7_6_1_91 41 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 107 216 (accept_3_4 40 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 107 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 39 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 107 216
  (Polychromatic418967fa.accept_7_3_2_6_1_56 38 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 107 216 (accept_3_4 37 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 107 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 36 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 107 216 (Polychromatic418967fa.accept_13_9_3_8_1_573 35 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 107 216 (accept_3_4 34 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 107 216 (Polychromatic418967fa.accept_10_3_7_6_1_659 33 107
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 107 216
  (Polychromatic418967fa.accept_7_4_2_6_1_337 32 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 107 216 (accept_3_4 31 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 107 216 (Polychromatic418967fa.accept_19_11_12_7_1_3188 30 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 107 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 29 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 107 216 (accept_3_4 28 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 107 216 (Polychromatic418967fa.accept_15_12_2_6_1_2127 27 107 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 107 216
  (Polychromatic418967fa.accept_11_4_8_7_1_819 26 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 107 216 (accept_3_4 25 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 107 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 24 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 107 216 (Polychromatic418967fa.accept_10_3_7_6_1_659 23 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 107 216 (accept_3_4 22 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 107 216 (Polychromatic418967fa.accept_10_1_7_6_1_91 21 107 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 107 216
  (Polychromatic418967fa.accept_13_7_3_8_1_1750 20 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 107 216 (accept_3_4 19 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 107 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 18 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 107 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 17 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 107 216 (accept_3_4 16 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 107 216 (Polychromatic418967fa.accept_7_1_2_6_1_55 15 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 107 216
  (Polychromatic418967fa.accept_19_14_12_7_1_10027 14 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 107 216 (accept_3_4 13 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 107 216 (Polychromatic418967fa.accept_15_12_2_6_1_2127 12 107 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 107 216 (Polychromatic418967fa.accept_7_4_2_6_1_337 11 107 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 107 216 (accept_3_4 10 107 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 107 216 (Polychromatic418967fa.accept_13_9_3_8_1_573 9
  107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 107 216
  (Polychromatic418967fa.accept_7_1_2_6_1_55 8 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 107 216 (accept_3_4 7 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  107 216 (Polychromatic418967fa.accept_20_6_7_16_1_5437 6 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 107 216 (Polychromatic418967fa.accept_13_5_3_8_1_1117 5 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 107 216 (accept_3_4 4 107 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 107 216 (Polychromatic418967fa.accept_7_3_2_6_1_56 3 107 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 107 216
  (Polychromatic418967fa.accept_29_2_20_13_1_12780 2 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 107 216 (accept_3_4 1 107 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one
  107 216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 106 216 (allA_succ_of_accept 105 106 216 (Polychromatic418967fa.accept_14_7_8_6_1_1164 105 106 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 106 216 2 52 53 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 106 216
  (Polychromatic418967fa.accept_7_5_1_6_1_163 103 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 106 216 2 51 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 106 216 (accept_3_5 101 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 106 216 2 50 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 106 216 (Polychromatic418967fa.accept_15_9_1_6_1_657 99 106 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 106 216 2 49 53 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 106 216
  (Polychromatic418967fa.accept_13_6_2_8_1_1782 97 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 106 216 2 48 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 106 216 (accept_3_5 95 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 106 216 2 47 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 106 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 93 106 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 106 216 2 46 53 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 106 216
  (Polychromatic418967fa.accept_14_7_8_6_1_1164 91 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 106 216 2 45 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 106 216 (accept_3_5 89 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 106 216 2 44 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 106 216 (Polychromatic418967fa.accept_17_2_4_12_1_6587 87 106 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 106 216 2 43 53 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 106 216
  (Polychromatic418967fa.accept_13_7_2_8_1_1746 85 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 106 216 2 42 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 106 216 (accept_3_5 83 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 106 216 2 41 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 106 216 (Polychromatic418967fa.accept_20_1_6_16_1_6991 81 106 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 106 216 2 40 53 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 106 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 79 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 106 216 2 39 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 106 216 (accept_3_5 77 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 106 216 2 38 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 106 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 75 106 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 106 216 2 37 53 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 106 216
  (Polychromatic418967fa.accept_26_21_2_8_1_10996 73 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 72 106 216 2 36 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 71 106 216 (accept_3_5 71 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 106 216 2 35 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 106 216 (Polychromatic418967fa.accept_15_9_1_6_1_657 69 106 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 106 216 2 34 53 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 106 216
  (Polychromatic418967fa.accept_15_7_1_6_1_6150 67 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 106 216 2 33 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 106 216 (accept_3_5 65 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 64 106 216 2 32 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 63 106 216 (Polychromatic418967fa.accept_14_7_8_6_1_1164 63 106 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 106 216 2 31 53 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 106 216
  (Polychromatic418967fa.accept_7_5_1_6_1_163 61 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 106 216 2 30 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 106 216 (accept_3_5 59 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 106 216 2 29 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 106 216 (Polychromatic418967fa.accept_20_17_6_16_1_8482 57 106 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 106 216 2 28 53 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 106 216
  (Polychromatic418967fa.accept_15_10_1_6_1_3033 55 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 106 216 2 27 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 106 216 (accept_3_5 53 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 106 216 2 26 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 106 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 51 106 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 106 216 2 25 53 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 106 216
  (Polychromatic418967fa.accept_13_10_2_8_1_2603 49 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 106 216 2 24 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 106 216 (accept_3_5 47 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 106 216 2 23 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 106 216 (Polychromatic418967fa.accept_13_6_2_8_1_1782 45 106 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 106 216 2 22 53 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 106 216
  (Polychromatic418967fa.accept_17_9_4_12_1_2958 43 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 106 216 2 21 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 106 216 (accept_3_5 41 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 106 216 2 20 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 39 106 216 (Polychromatic418967fa.accept_15_9_1_6_1_657 39 106 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 106 216 2 19 53 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 106 216
  (Polychromatic418967fa.accept_7_2_1_6_1_173 37 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 106 216 2 18 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 106 216 (accept_3_5 35 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 34 106 216 2 17 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 33 106 216 (Polychromatic418967fa.accept_7_5_1_6_1_163 33 106 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 32 106 216 2 16 53 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 106 216
  (Polychromatic418967fa.accept_19_12_11_7_1_5837 31 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 30 106 216 2 15 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 29 106 216 (accept_3_5 29 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 28 106 216 2 14 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 27 106 216 (Polychromatic418967fa.accept_19_8_11_7_1_11474 27 106 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 26 106 216 2 13 53 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 106 216
  (Polychromatic418967fa.accept_15_10_1_6_1_3033 25 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 106 216 2 12 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 106 216 (accept_3_5 23 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 22 106 216 2 11 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 21 106 216 (Polychromatic418967fa.accept_14_7_8_6_1_1164 21 106 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 106 216 2 10 53 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 106 216
  (Polychromatic418967fa.accept_7_5_1_6_1_163 19 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 106 216 2 9 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 106 216 (accept_3_5 17 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 106 216 2 8 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 15 106 216 (Polychromatic418967fa.accept_19_15_11_7_1_8711 15 106 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 106 216 2 7 53 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 106 216
  (Polychromatic418967fa.accept_19_13_11_7_1_4451 13 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 106 216 2 6 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 106 216 (accept_3_5 11 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 10 106 216 2 5 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 9 106 216 (Polychromatic418967fa.accept_7_2_1_6_1_173 9 106 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 8 106 216 2 4 53 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 106 216
  (Polychromatic418967fa.accept_13_7_2_8_1_1746 7 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 106 216 2 3 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 106 216 (accept_3_5 5 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 106
  216 2 2 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 3
  106 216 (Polychromatic418967fa.accept_15_3_1_6_1_206 3 106 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 2 106 216 2 1 53 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 1 106 216 (Polychromatic418967fa.accept_20_1_6_16_1_6991 1 106 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 106
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 105 216 (allA_succ_of_accept 104 105 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 104 105 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 105 216
  (Polychromatic418967fa.accept_13_12_1_8_1_1779 103 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 105 216 3 34 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 105 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 101 105 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 105 216
  (Polychromatic418967fa.accept_11_1_6_7_1_116 100 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 99 105 216 3 33 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 98 105 216 (Polychromatic418967fa.accept_13_7_1_8_1_1778 98 105 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 105 216
  (Polychromatic418967fa.accept_13_6_1_8_1_1116 97 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 105 216 3 32 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 105 216 (Polychromatic418967fa.accept_16_15_9_8_1_2440 95 105 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 105 216
  (Polychromatic418967fa.accept_10_4_5_6_1_651 94 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 93 105 216 3 31 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 92 105 216 (Polychromatic418967fa.accept_14_8_7_6_1_1159 92 105 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 105 216
  (Polychromatic418967fa.accept_10_1_5_6_1_649 91 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 105 216 3 30 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 105 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 89 105 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 105 216
  (Polychromatic418967fa.accept_23_19_13_9_1_2861 88 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 87 105 216 3 29 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 86 105 216 (Polychromatic418967fa.accept_22_20_17_18_1_11276 86 105 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 105 216
  (Polychromatic418967fa.accept_13_7_1_8_1_1778 85 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 105 216 3 28 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 105 216 (Polychromatic418967fa.accept_13_5_1_8_1_1115 83 105 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 105 216
  (Polychromatic418967fa.accept_22_16_17_18_1_6361 82 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 81 105 216 3 27 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 80 105 216 (Polychromatic418967fa.accept_23_11_13_9_1_4401 80 105 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 105 216
  (Polychromatic418967fa.accept_10_9_5_6_1_691 79 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 105 216 3 26 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 105 216 (Polychromatic418967fa.accept_13_12_1_8_1_1779 77 105 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 105 216
  (Polychromatic418967fa.accept_13_11_1_8_1_1776 76 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 75 105 216 3 25 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 74 105 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 74 105 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 105 216
  (Polychromatic418967fa.accept_19_16_10_7_1_8710 73 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 72 105 216 3 24 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 71 105 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 71 105 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 105 216
  (Polychromatic418967fa.accept_13_5_1_8_1_1115 70 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 69 105 216 3 23 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 68 105 216 (Polychromatic418967fa.accept_16_4_9_8_1_2509 68 105 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 105 216
  (Polychromatic418967fa.accept_11_1_6_7_1_116 67 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 105 216 3 22 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 105 216 (Polychromatic418967fa.accept_16_1_9_8_1_2438 65 105 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 105 216
  (Polychromatic418967fa.accept_10_4_5_6_1_651 64 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 63 105 216 3 21 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 62 105 216 (Polychromatic418967fa.accept_19_5_10_7_1_5887 62 105 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 105 216
  (Polychromatic418967fa.accept_10_1_5_6_1_649 61 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 105 216 3 20 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 105 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 59 105 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 105 216 (Polychromatic418967fa.accept_13_6_1_8_1_1116
  58 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 57 105 216 3 19 35 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 56 105 216
  (Polychromatic418967fa.accept_11_1_6_7_1_116 56 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 105 216 (Polychromatic418967fa.accept_14_13_7_6_1_3525 55 105 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 105 216 3 18 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 105 216
  (Polychromatic418967fa.accept_25_3_5_16_1_12779 53 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 105 216 (Polychromatic418967fa.accept_16_4_9_8_1_2509 52 105 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 51 105 216 3 17 35 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 50 105 216
  (Polychromatic418967fa.accept_13_11_1_8_1_1776 50 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 105 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 49 105 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 105 216 3 16 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 105 216 (Polychromatic418967fa.accept_16_15_9_8_1_2440
  47 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 105 216
  (Polychromatic418967fa.accept_13_7_1_8_1_1778 46 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 45 105 216 3 15 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 44 105 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 44 105 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 105 216 (Polychromatic418967fa.accept_14_1_7_6_1_3604
  43 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 105 216 3 14 35 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 105 216
  (Polychromatic418967fa.accept_10_1_5_6_1_649 41 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 105 216 (Polychromatic418967fa.accept_25_15_5_16_1_12778 40 105 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 39 105 216 3 13 35 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 38 105 216
  (Polychromatic418967fa.accept_13_12_1_8_1_1779 38 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 105 216 (Polychromatic418967fa.accept_13_11_1_8_1_1776 37 105 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 36 105 216 3 12 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 105 216 (Polychromatic418967fa.accept_13_9_1_8_1_1742
  35 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 105 216
  (Polychromatic418967fa.accept_10_4_5_6_1_651 34 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 33 105 216 3 11 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 32 105 216 (Polychromatic418967fa.accept_13_6_1_8_1_1116 32 105 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 105 216
  (Polychromatic418967fa.accept_10_1_5_6_1_649 31 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 105 216 3 10 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 105 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 29 105 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 105 216
  (Polychromatic418967fa.accept_16_12_9_8_1_2508 28 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 27 105 216 3 9 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 26 105 216 (Polychromatic418967fa.accept_22_4_17_18_1_12777 26 105 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 105 216
  (Polychromatic418967fa.accept_13_12_1_8_1_1779 25 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 105 216 3 8 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 105 216 (Polychromatic418967fa.accept_11_1_6_7_1_116 23 105 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 105 216 (Polychromatic418967fa.accept_13_9_1_8_1_1742 22 105
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 21 105 216 3 7 35 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 20 105 216
  (Polychromatic418967fa.accept_13_7_1_8_1_1778 20 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 105 216 (Polychromatic418967fa.accept_10_9_5_6_1_691 19 105 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 105 216 3 6 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 105 216 (Polychromatic418967fa.accept_16_1_9_8_1_2438
  17 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 105 216
  (Polychromatic418967fa.accept_19_16_10_7_1_8710 16 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 15 105 216 3 5 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 14 105 216 (Polychromatic418967fa.accept_10_4_5_6_1_651 14 105 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 105 216
  (Polychromatic418967fa.accept_14_13_7_6_1_3525 13 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 105 216 3 4 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 11 105 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 11 105 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 105 216 (Polychromatic418967fa.accept_20_10_5_16_1_7004 10 105
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 9 105 216 3 3 35 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 8 105 216
  (Polychromatic418967fa.accept_14_8_7_6_1_1159 8 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 105 216 (Polychromatic418967fa.accept_13_7_1_8_1_1778 7 105 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 105 216 3 2 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5 105 216 (Polychromatic418967fa.accept_13_5_1_8_1_1115 5 105 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 105 216
  (Polychromatic418967fa.accept_10_4_5_6_1_651 4 105 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 3 105 216 3 1 35 72 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 2 105 216 (Polychromatic418967fa.accept_25_2_5_16_1_12776 2 105 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 105 216 (Polychromatic418967fa.accept_10_1_5_6_1_649 1 105 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 105
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 104 216 (allA_succ_of_accept 103 104 216 (accept_3_4 103 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 104 216 2 51 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 104 216 (Polychromatic418967fa.accept_22_13_16_18_1_8091 101 104 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 104 216 4 25 26 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 104 216
  (Polychromatic418967fa.accept_15_9_14_6_1_3004 99 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 104 216 2 49 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 104 216 (accept_3_4 97 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 104 216 8 12 13 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 104 216 (Polychromatic418967fa.accept_10_5_4_6_1_319 95 104 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 104 216 2 47 52 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 104 216
  (Polychromatic418967fa.accept_19_17_9_7_1_3171 93 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 104 216 4 23 26 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 104 216 (accept_3_4 91 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 104 216 2 45 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 104 216 (Polychromatic418967fa.accept_17_4_2_12_1_6554 89 104 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 104 216 8 11 13 27 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 104 216
  (Polychromatic418967fa.accept_19_11_9_7_1_4447 87 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 104 216 2 43 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 104 216 (accept_3_4 85 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 104 216 4 21 26 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 104 216 (Polychromatic418967fa.accept_15_8_14_6_1_3003 83 104 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 104 216 2 41 52 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 104 216
  (Polychromatic418967fa.accept_19_5_9_7_1_3137 81 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 104 216 8 10 13 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 104 216 (accept_3_4 79 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 104 216 2 39 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 104 216 (Polychromatic418967fa.accept_21_14_20_6_1_9817 77 104 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 104 216 4 19 26 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 104 216
  (Polychromatic418967fa.accept_10_5_4_6_1_319 75 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 104 216 2 37 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 104 216 (accept_3_4 73 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 104 216 8 9 13 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 71 104 216 (Polychromatic418967fa.accept_22_5_16_18_1_12775 71 104 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 104 216 2 35 52 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 104 216
  (Polychromatic418967fa.accept_15_9_14_6_1_3004 69 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 104 216 4 17 26 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 104 216 (accept_3_4 67 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 104 216 2 33 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 104 216 (Polychromatic418967fa.accept_10_5_4_6_1_319 65 104 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 104 216 8 8 13 27 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 104 216
  (Polychromatic418967fa.accept_25_13_4_16_1_12774 63 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 62 104 216 2 31 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 61 104 216 (accept_3_4 61 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 104 216 4 15 26 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 104 216 (Polychromatic418967fa.accept_19_2_9_7_1_11483 59 104 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 104 216 2 29 52 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 104 216
  (Polychromatic418967fa.accept_17_6_2_12_1_1992 57 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 104 216 8 7 13 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 55 104 216 (accept_3_4 55 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54
  104 216 2 27 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 104 216 (Polychromatic418967fa.accept_11_9_5_7_1_815 53 104 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 104 216 4 13 26 54 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 104 216 (Polychromatic418967fa.accept_19_13_9_7_1_2038
  51 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 104 216 2 25 52 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 104 216
  (accept_3_4 49 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 104 216 8 6 13 27 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 104 216
  (Polychromatic418967fa.accept_21_5_20_6_1_12773 47 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 46 104 216 2 23 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 45 104 216 (Polychromatic418967fa.accept_10_5_4_6_1_319 45 104 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 104 216 4 11 26 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 104 216 (accept_3_4 43 104 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 104 216 2 21 52 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 104 216
  (Polychromatic418967fa.accept_17_7_2_12_1_1069 41 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 40 104 216 8 5 13 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 39 104 216 (Polychromatic418967fa.accept_15_9_14_6_1_3004 39 104 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 38 104 216 2 19 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 104 216 (accept_3_4 37 104 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 36 104 216 4 9 26 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 35 104 216 (Polychromatic418967fa.accept_10_5_4_6_1_319 35 104 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 104 216 2 17 52 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 104 216
  (Polychromatic418967fa.accept_22_11_16_18_1_12772 33 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 32 104 216 8 4 13 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 31 104 216 (accept_3_4 31 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 104 216 2 15 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 104 216 (Polychromatic418967fa.accept_19_10_9_7_1_8696 29 104 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 104 216 4 7 26 54 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 104 216
  (Polychromatic418967fa.accept_17_10_2_12_1_1070 27 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 26 104 216 2 13 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 25 104 216 (accept_3_4 25 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 104 216 8 3 13 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 23 104 216 (Polychromatic418967fa.accept_15_8_14_6_1_3003 23 104 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 104 216 2 11 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 104 216 (Polychromatic418967fa.accept_17_4_2_12_1_6554
  21 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 20 104 216 4 5 26 54
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 104 216
  (accept_3_4 19 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 18 104 216 2 9 52 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 17 104 216
  (Polychromatic418967fa.accept_19_17_9_7_1_3171 17 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 16 104 216 8 2 13 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 15 104 216 (Polychromatic418967fa.accept_10_5_4_6_1_319 15 104 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 14 104 216 2 7 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 104 216 (accept_3_4 13 104 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 12 104 216 4 3 26 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 11 104 216 (Polychromatic418967fa.accept_19_11_9_7_1_4447 11 104
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 104 216 2 5 52 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 104 216
  (Polychromatic418967fa.accept_11_9_5_7_1_815 9 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 104 216 8 1 13 27 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 104 216 (accept_3_4 7 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 104
  216 2 3 52 108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  104 216 (Polychromatic418967fa.accept_10_5_4_6_1_319 5 104 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 104 216 4 1 26 54 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 3 104 216 (Polychromatic418967fa.accept_21_3_20_6_1_5126 3 104 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 104 216 2 1 52 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 104 216 (accept_3_4 1 104 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 104
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  103 216 (allA_succ_of_accept 102 103 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 102 103 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 103 216 (accept_3_5 101 103 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 100 103 216 (Polychromatic418967fa.accept_13_9_12_8_1_570 100 103 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 103 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 99 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 103 216 (accept_3_5 98 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 103 216 (Polychromatic418967fa.accept_10_7_3_6_1_644 97 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 103 216 (Polychromatic418967fa.accept_11_8_4_7_1_1303 96 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 103 216 (accept_3_5 95 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 103 216 (Polychromatic418967fa.accept_15_4_13_6_1_642 94 103
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 103 216
  (Polychromatic418967fa.accept_20_13_3_16_1_4020 93 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 103 216 (accept_3_5 92 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 103 216 (Polychromatic418967fa.accept_11_3_4_7_1_114 91 103 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 103 216 (Polychromatic418967fa.accept_19_14_8_7_1_12706 90 103
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 103 216 (accept_3_5 89 103
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 103 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 88 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 87 103 216 (Polychromatic418967fa.accept_10_7_3_6_1_644 87 103 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 103 216 (accept_3_5 86 103 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 85 103 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 85 103 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 103 216 (Polychromatic418967fa.accept_16_4_7_8_1_5753
  84 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 103 216 (accept_3_5 83
  103 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 103 216
  (Polychromatic418967fa.accept_13_4_12_8_1_197 82 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 81 103 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 81 103 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 103 216 (accept_3_5 80 103 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 103 216 (Polychromatic418967fa.accept_10_9_3_6_1_686 79 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 103 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 78 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 103 216 (accept_3_5 77 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 103 216 (Polychromatic418967fa.accept_16_12_7_8_1_1589 76 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 103 216 (Polychromatic418967fa.accept_13_10_12_8_1_2550 75 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 103 216 (accept_3_5 74 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 103 216 (Polychromatic418967fa.accept_16_9_7_8_1_1588 73 103
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 103 216
  (Polychromatic418967fa.accept_13_7_12_8_1_199 72 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 103 216 (accept_3_5 71 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 103 216 (Polychromatic418967fa.accept_13_5_12_8_1_198 70 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 103 216 (Polychromatic418967fa.accept_10_9_3_6_1_686 69 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 103 216 (accept_3_5 68 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 103 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 67 103 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 103 216
  (Polychromatic418967fa.accept_13_1_12_8_1_1818 66 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 103 216 (accept_3_5 65 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 103 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 64 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 103 216 (Polychromatic418967fa.accept_11_8_4_7_1_1303 63 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 103 216 (accept_3_5 62 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 103 216 (Polychromatic418967fa.accept_13_9_12_8_1_570 61 103
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 103 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 60 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 103 216 (accept_3_5 59 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 103 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 58 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 103 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 57 103 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 103 216 (accept_3_5 56 103 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 103 216 (Polychromatic418967fa.accept_14_13_5_6_1_2747 55 103 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 103 216
  (Polychromatic418967fa.accept_19_16_8_7_1_7226 54 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 103 216 (accept_3_5 53 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 103 216 (Polychromatic418967fa.accept_11_8_4_7_1_1303 52 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 103 216 (Polychromatic418967fa.accept_29_22_16_13_1_12771 51 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 103 216 (accept_3_5 50 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 103 216 (Polychromatic418967fa.accept_10_9_3_6_1_686 49 103
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 103 216
  (Polychromatic418967fa.accept_10_8_3_6_1_685 48 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 103 216 (accept_3_5 47 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 103 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 46 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 103 216 (Polychromatic418967fa.accept_21_3_19_6_1_5081 45 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 103 216 (accept_3_5 44 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 103 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 43 103 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 103 216
  (Polychromatic418967fa.accept_25_17_3_16_1_12770 42 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 103 216 (accept_3_5 41 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 103 216 (Polychromatic418967fa.accept_13_1_12_8_1_1818 40 103 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 103 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 39 103 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 103 216 (accept_3_5 38 103 216
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 103 216 (Polychromatic418967fa.accept_10_7_3_6_1_644
  37 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 103 216
  (Polychromatic418967fa.accept_7_1_5_6_1_59 36 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 103 216 (accept_3_5 35 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 103 216 (Polychromatic418967fa.accept_15_4_13_6_1_642 34 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 103 216 (Polychromatic418967fa.accept_13_7_12_8_1_199 33 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 103 216 (accept_3_5 32 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 103 216 (Polychromatic418967fa.accept_13_5_12_8_1_198 31 103
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 103 216
  (Polychromatic418967fa.accept_11_8_4_7_1_1303 30 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 103 216 (accept_3_5 29 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 103 216 (Polychromatic418967fa.accept_10_8_3_6_1_685 28 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 103 216 (Polychromatic418967fa.accept_10_7_3_6_1_644 27 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 103 216 (accept_3_5 26 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 103 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 25 103 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 103 216
  (Polychromatic418967fa.accept_21_3_19_6_1_5081 24 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 103 216 (accept_3_5 23 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 103 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 22 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 103 216 (Polychromatic418967fa.accept_22_21_15_18_1_4744 21 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 103 216 (accept_3_5 20 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 103 216 (Polychromatic418967fa.accept_10_9_3_6_1_686 19 103
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 103 216
  (Polychromatic418967fa.accept_7_4_5_6_1_344 18 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 103 216 (accept_3_5 17 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 103 216 (Polychromatic418967fa.accept_17_16_1_12_1_6584 16 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 103 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 15 103 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 103 216 (accept_3_5 14 103 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 103 216 (Polychromatic418967fa.accept_14_13_5_6_1_2747 13 103 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 103 216
  (Polychromatic418967fa.accept_16_12_7_8_1_1589 12 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 103 216 (accept_3_5 11 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 103 216 (Polychromatic418967fa.accept_13_10_12_8_1_2550 10 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 103 216 (Polychromatic418967fa.accept_10_9_3_6_1_686 9 103 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 103 216 (accept_3_5 8 103 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 103 216 (Polychromatic418967fa.accept_10_7_3_6_1_644 7 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 103 216
  (Polychromatic418967fa.accept_17_6_1_12_1_4115 6 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 103 216 (accept_3_5 5 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  103 216 (Polychromatic418967fa.accept_7_4_5_6_1_344 4 103 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 103 216 (Polychromatic418967fa.accept_11_3_4_7_1_114 3 103 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 103 216 (accept_3_5 2 103 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 103 216 (Polychromatic418967fa.accept_7_1_5_6_1_59 1 103 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 103
  216))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  102 216 (allA_succ_of_accept 101 102 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 101 102 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 102 216 2 50 51 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 99 102 216 3 33 34 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 98 102 216 2 49 51 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 102 216
  (Polychromatic418967fa.accept_13_6_11_8_1_1111 97 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 102 216 6 16 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 102 216 (Polychromatic418967fa.accept_13_4_11_8_1_1768 95 102 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 102 216 2 47 51 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 93 102 216 3 31 34 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 92 102 216 2 46 51 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 102 216
  (Polychromatic418967fa.accept_10_1_2_6_1_638 91 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 102 216 6 15 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 102 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 89 102 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 102 216 2 44 51 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 87 102 216 3 29 34 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 86 102 216 2 43 51 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 102 216
  (Polychromatic418967fa.accept_15_10_12_6_1_3000 85 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 84 102 216 6 14 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 83 102 216 (Polychromatic418967fa.accept_21_20_18_6_1_5094 83 102 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 102 216 2 41 51 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 81 102 216 3 27 34 72
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 80 102 216 2 40 51
  108 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 102 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 79 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 102 216 6 13 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 102 216 (Polychromatic418967fa.accept_15_2_12_6_1_3063 77 102 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 102 216 2 38 51 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 75 102 216 3 25 34 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 74 102 216 2 37 51 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 102 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 73 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 102 216 6 12 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 102 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 71 102 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 102 216 2 35 51 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 69 102 216 3 23 34 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 68 102 216 2 34 51 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 102 216
  (Polychromatic418967fa.accept_15_7_12_6_1_1327 67 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 102 216 6 11 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 102 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 65 102 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 102 216 2 32 51 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 63 102 216 3 21 34 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 62 102 216 2 31 51 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 102 216
  (Polychromatic418967fa.accept_7_5_4_6_1_167 61 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 102 216 6 10 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 102 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 59 102 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 102 216 2 29 51 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 57 102 216 3 19 34 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 56 102 216 2 28 51 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 102 216
  (Polychromatic418967fa.accept_13_3_11_8_1_1094 55 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 102 216 6 9 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 53 102 216 (Polychromatic418967fa.accept_13_1_11_8_1_2562 53 102 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 102 216 2 26 51 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 51 102 216 3 17 34 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 50 102 216 2 25 51 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 102 216
  (Polychromatic418967fa.accept_13_10_11_8_1_1770 49 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 48 102 216 6 8 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 47 102 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 47 102 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 102 216 2 23 51 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 45 102 216 3 15 34 72 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 44 102 216 2 22 51 108
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 102 216
  (Polychromatic418967fa.accept_11_10_3_7_1_2564 43 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 102 216 6 7 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 41 102 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 41 102 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 102 216 2 20 51 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 39 102 216 3 13 34 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 38 102 216 2 19 51 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 37 102 216
  (Polychromatic418967fa.accept_7_2_4_6_1_166 37 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 102 216 6 6 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 35 102 216 (Polychromatic418967fa.accept_13_9_11_8_1_195 35 102 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 102 216 2 17 51 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 33 102 216 3 11 34 72 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 32 102 216 2 16 51 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 31 102 216
  (Polychromatic418967fa.accept_7_3_4_6_1_329 31 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 102 216 6 5 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 29 102 216 (Polychromatic418967fa.accept_13_3_11_8_1_1094 29 102 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 102 216 2 14 51 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 27 102 216 3 9 34 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 26 102 216 2 13 51 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 25 102 216
  (Polychromatic418967fa.accept_15_10_12_6_1_3000 25 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 24 102 216 6 4 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 23 102 216 (Polychromatic418967fa.accept_7_2_4_6_1_166 23 102 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 102 216 2 11 51 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 21 102 216 3 7 34 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 20 102 216 2 10 51 108 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 19 102 216
  (Polychromatic418967fa.accept_7_5_4_6_1_167 19 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 102 216 6 3 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 17 102 216 (Polychromatic418967fa.accept_7_3_4_6_1_329 17 102 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 102 216 2 8 51 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 15 102 216 3 5 34 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 14 102 216 2 7 51 108 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 13 102 216
  (Polychromatic418967fa.accept_21_13_18_6_1_6676 13 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 12 102 216 6 2 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 11 102 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 11 102 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 102 216 2 5 51 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 9 102 216 3 3 34 72 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 8 102 216 2 4 51 108 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 7 102 216
  (Polychromatic418967fa.accept_15_7_12_6_1_1327 7 102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 6 102 216 6 1 17 36 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 5 102 216 (Polychromatic418967fa.accept_7_5_4_6_1_167 5 102 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 4 102 216 2 2 51 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 3 102 216 3 1 34 72 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_gcd 2 102 216 2 1 51 108 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 102 216 (Polychromatic418967fa.accept_10_1_2_6_1_638 1
  102 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 102
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ
  101 216 (allA_succ_of_accept 100 101 216 (accept_3_4 100 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 101 216 (Polychromatic418967fa.accept_15_9_11_6_1_637 99 101 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 101 216 (Polychromatic418967fa.accept_13_7_10_8_1_567 98 101
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 101 216 (accept_3_4 97 101
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 101 216
  (Polychromatic418967fa.accept_13_5_10_8_1_1127 96 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 101 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 95 101 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 101 216 (accept_3_4 94 101 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 101 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 93 101 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 101 216 (Polychromatic418967fa.accept_10_2_1_6_1_634
  92 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 101 216 (accept_3_4 91
  101 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 101 216
  (Polychromatic418967fa.accept_13_12_10_8_1_3343 90 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 101 216 (Polychromatic418967fa.accept_13_11_10_8_1_1804 89 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 101 216 (accept_3_4 88 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 101 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 87 101
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 101 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 86 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 101 216 (accept_3_4 85 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 101 216 (Polychromatic418967fa.accept_15_9_11_6_1_637 84 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 101 216 (Polychromatic418967fa.accept_13_5_10_8_1_1127 83 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 101 216 (accept_3_4 82 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 101 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 81 101 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 101 216
  (Polychromatic418967fa.accept_13_2_10_8_1_1126 80 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 101 216 (accept_3_4 79 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 101 216 (Polychromatic418967fa.accept_15_3_11_6_1_3083 78 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 101 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 77 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 101 216 (accept_3_4 76 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 101 216 (Polychromatic418967fa.accept_10_5_1_6_1_672 75 101
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 101 216
  (Polychromatic418967fa.accept_7_4_3_6_1_340 74 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 101 216 (accept_3_4 73 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 101 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 72 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 101 216 (Polychromatic418967fa.accept_19_14_6_7_1_7223 71 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 101 216 (accept_3_4 70 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 101 216 (Polychromatic418967fa.accept_13_4_10_8_1_1817 69 101
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 101 216
  (Polychromatic418967fa.accept_16_4_5_8_1_2425 68 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 101 216 (accept_3_4 67 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 101 216 (Polychromatic418967fa.accept_14_10_3_6_1_2728 66 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 101 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 65 101 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 101 216 (accept_3_4 64 101 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 101 216 (Polychromatic418967fa.accept_13_11_10_8_1_1804 63 101 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 101 216
  (Polychromatic418967fa.accept_10_2_1_6_1_634 62 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 101 216 (accept_3_4 61 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 101 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 60 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 101 216 (Polychromatic418967fa.accept_13_7_10_8_1_567 59 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 101 216 (accept_3_4 58 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 101 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 57 101
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 101 216
  (Polychromatic418967fa.accept_13_4_10_8_1_1817 56 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 101 216 (accept_3_4 55 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 101 216 (Polychromatic418967fa.accept_13_2_10_8_1_1126 54 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 101 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 53 101 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 101 216 (accept_3_4 52 101 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 101 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 51 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 101 216
  (Polychromatic418967fa.accept_13_11_10_8_1_1804 50 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 101 216 (accept_3_4 49 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 101 216 (Polychromatic418967fa.accept_15_3_11_6_1_3083 48 101 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 101 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 47 101
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 101 216 (accept_3_4 46 101
  216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 101 216
  (Polychromatic418967fa.accept_10_5_1_6_1_672 45 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 101 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 44 101 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 101 216 (accept_3_4 43 101 216 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 101 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 42 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 101 216
  (Polychromatic418967fa.accept_13_2_10_8_1_1126 41 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 101 216 (accept_3_4 40 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 101 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 39 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 101 216 (Polychromatic418967fa.accept_13_12_10_8_1_3343 38 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 101 216 (accept_3_4 37 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 101 216 (Polychromatic418967fa.accept_16_4_5_8_1_2425 36 101
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 101 216
  (Polychromatic418967fa.accept_10_5_1_6_1_672 35 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 101 216 (accept_3_4 34 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 101 216 (Polychromatic418967fa.accept_13_7_10_8_1_567 33 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 101 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 32 101 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 101 216 (accept_3_4 31 101 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 101 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 30 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 101 216
  (Polychromatic418967fa.accept_16_13_5_8_1_5814 29 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 101 216 (accept_3_4 28 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 101 216 (Polychromatic418967fa.accept_10_7_1_6_1_673 27 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 101 216 (Polychromatic418967fa.accept_20_6_1_16_1_4059 26 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 101 216 (accept_3_4 25 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 101 216 (Polychromatic418967fa.accept_13_11_10_8_1_1804 24 101
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 101 216
  (Polychromatic418967fa.accept_7_2_3_6_1_4 23 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 101 216 (accept_3_4 22 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 101 216 (Polychromatic418967fa.accept_26_21_23_8_1_5203 21 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 101 216 (Polychromatic418967fa.accept_11_9_2_7_1_1298 20 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 101 216 (accept_3_4 19 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 101 216 (Polychromatic418967fa.accept_7_4_3_6_1_340 18 101 216
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 101 216
  (Polychromatic418967fa.accept_10_7_1_6_1_673 17 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 101 216 (accept_3_4 16 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 101 216 (Polychromatic418967fa.accept_10_5_1_6_1_672 15 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 101 216 (Polychromatic418967fa.accept_19_14_6_7_1_7223 14 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 101 216 (accept_3_4 13 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 101 216 (Polychromatic418967fa.accept_10_2_1_6_1_634 12 101
  216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 101 216
  (Polychromatic418967fa.accept_7_4_3_6_1_340 11 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 101 216 (accept_3_4 10 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  101 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 9 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 101 216 (Polychromatic418967fa.accept_19_8_6_7_1_7216 8 101 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 101 216 (accept_3_4 7 101 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 101 216 (Polychromatic418967fa.accept_20_6_1_16_1_4059 6 101 216 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 101 216
  (Polychromatic418967fa.accept_10_5_1_6_1_672 5 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 101 216 (accept_3_4 4 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  101 216 (Polychromatic418967fa.accept_15_3_11_6_1_3083 3 101 216 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 101 216 (Polychromatic418967fa.accept_7_2_3_6_1_4 2 101 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 101 216 (accept_3_4 1 101 216 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 101
  216)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (Polychromatic418967fa.branch_216_segment_000)))))))))))))))))))))))))))))))))))))))))))))))))))))))))


