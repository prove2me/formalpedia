-- Prove2me | Definitions.hex_59.hex_d0.Def_Polychromatic418967fa_Branch278_Segment001
-- name    : Polychromatic418967fa_Branch278_Segment001
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:54:27.04885+00:00
-- url     : https://prove2.me/theorems/59d0c781-32f8-498a-8614-581f907cf3eb
-- title:
--   Polychromatic branch proof segment
-- statement:
--   Checked segment of the pinned Polychromatic branch proof. Kernel types, definition values and allowed axioms match the original proof.
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/FourThree/Compute.lean

import Definitions.hex_c1.hex_a3.Def_Polychromatic418967fa_Helpers016
import Definitions.hex_83.hex_63.Def_Polychromatic418967fa_Branch278_Segment000
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.defProp false

def Polychromatic418967fa.branch_278_segment_001 : allB 185 278 :=
  allB_succ' 95 184 278 (Eq.refl Bool.true) (allA_of_3_0 95 184 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ'
  96 183 278 (Eq.refl Bool.true) (allA_succ_of_accept 95 183 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 95 183 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 183 278 (accept_3_2 94 183 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 93
  183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 183 278
  (Polychromatic418967fa.accept_9_2_3_8_1_318 92 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 183 278 (accept_3_2 91 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 183 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 90 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 89 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 183 278 (accept_3_2 88 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 183 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 87 183 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 183 278
  (Polychromatic418967fa.accept_9_5_3_8_1_316 86 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 183 278 (accept_3_2 85 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 183 278 (Polychromatic418967fa.accept_13_6_1_5_1_3988 84 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 183 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 83 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 183 278 (accept_3_2 82 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 81 183 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 183 278
  (Polychromatic418967fa.accept_7_3_1_5_1_44 80 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 183 278 (accept_3_2 79 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 183 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 78 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 77 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 183 278 (accept_3_2 76 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 183 278 (Polychromatic418967fa.accept_10_5_3_8_1_1165 75 183 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 183 278
  (Polychromatic418967fa.accept_7_4_1_5_1_540 74 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 183 278 (accept_3_2 73 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 183 278 (Polychromatic418967fa.accept_15_12_3_8_1_5245 72 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 183 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 71 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 183 278 (accept_3_2 70 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 69 183 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 183 278
  (Polychromatic418967fa.accept_9_5_3_8_1_316 68 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 183 278 (accept_3_2 67 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 183 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 66 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 65 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 183 278 (accept_3_2 64 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 183 278 (Polychromatic418967fa.accept_16_15_7_6_1_1453 63 183 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 183 278
  (Polychromatic418967fa.accept_7_6_1_5_1_322 62 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 183 278 (accept_3_2 61 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 183 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 60 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 183 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 59 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 183 278 (accept_3_2 58 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 57 183 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 183 278
  (Polychromatic418967fa.accept_9_2_3_8_1_318 56 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 183 278 (accept_3_2 55 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 183 278 (Polychromatic418967fa.accept_11_10_7_3_1_3679 54 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 53 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 183 278 (accept_3_2 52 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 183 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 51 183 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 183 278
  (Polychromatic418967fa.accept_9_5_3_8_1_316 50 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 183 278 (accept_3_2 49 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 183 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 48 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 183 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 47 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 183 278 (accept_3_2 46 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 45 183 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 183 278
  (Polychromatic418967fa.accept_27_17_21_8_1_17070 44 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 183 278 (accept_3_2 43 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 183 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 42 183 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 41 183 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 183 278 (accept_3_2 40 183 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 183 278 (Polychromatic418967fa.accept_7_4_1_5_1_540
  39 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 183 278
  (Polychromatic418967fa.accept_7_3_1_5_1_44 38 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 183 278 (accept_3_2 37 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 183 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 36 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 183 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 35 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 183 278 (accept_3_2 34 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 33 183 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 183 278
  (Polychromatic418967fa.accept_7_4_1_5_1_540 32 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 183 278 (accept_3_2 31 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 183 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 30 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 29 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 183 278 (accept_3_2 28 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 183 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 27 183 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 183 278
  (Polychromatic418967fa.accept_10_6_3_8_1_1660 26 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 183 278 (accept_3_2 25 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 183 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 24 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 183 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 23 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 183 278 (accept_3_2 22 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 21 183 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 183 278
  (Polychromatic418967fa.accept_7_6_1_5_1_322 20 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 183 278 (accept_3_2 19 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 183 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 18 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 17 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 183 278 (accept_3_2 16 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 183 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 15 183 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 183 278
  (Polychromatic418967fa.accept_9_5_3_8_1_316 14 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 183 278 (accept_3_2 13 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 183 278 (Polychromatic418967fa.accept_13_12_1_5_1_1650 12 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 183 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 11 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 183 278 (accept_3_2 10 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 9 183 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 183 278
  (Polychromatic418967fa.accept_13_8_1_5_1_3176 8 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 183 278 (accept_3_2 7 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  183 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 6 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 183 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 5 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 183 278 (accept_3_2 4 183 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 183 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 3 183 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 183 278
  (Polychromatic418967fa.accept_9_2_3_8_1_318 2 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 183 278 (accept_3_2 1 183 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 183
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 97 182
  278 (Eq.refl Bool.true) (allA_succ_of_gcd 96 182 278 2 48 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 182 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 95 182 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 182 278 2 47 91 139 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 182 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 93 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 182 278 2 46 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 182 278 (accept_3_2 91 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 182 278 2 45 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 182 278 (Polychromatic418967fa.accept_18_17_2_8_1_6800 89 182 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 182 278 2 44 91 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 182 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 87 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 182 278 2 43 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 182 278 (accept_3_2 85 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 182 278 2 42 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 182 278 (Polychromatic418967fa.accept_19_7_11_12_1_13190 83 182 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 182 278 2 41 91 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 182 278
  (Polychromatic418967fa.accept_15_6_2_8_1_2223 81 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 182 278 2 40 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 182 278 (accept_3_2 79 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 182 278 2 39 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 182 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 77 182 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 182 278 2 38 91 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 182 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 75 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 182 278 2 37 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 182 278 (accept_3_2 73 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 182 278 2 36 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 182 278 (Polychromatic418967fa.accept_18_17_2_8_1_6800 71 182 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 182 278 2 35 91 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 182 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 69 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 182 278 2 34 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 182 278 (accept_3_2 67 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 182 278 2 33 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 182 278 (Polychromatic418967fa.accept_10_5_2_8_1_135 65 182 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 182 278 2 32 91 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 182 278
  (Polychromatic418967fa.accept_11_8_6_3_1_661 63 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 182 278 2 31 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 182 278 (accept_3_2 61 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 182 278 2 30 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 182 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 59 182 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 182 278 2 29 91 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 182 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 57 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 182 278 2 28 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 182 278 (accept_3_2 55 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 182 278 2 27 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 182 278 (Polychromatic418967fa.accept_11_9_6_3_1_1668 53 182 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 182 278 2 26 91 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 182 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 51 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 182 278 2 25 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 182 278 (accept_3_2 49 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 182 278 2 24 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 182 278 (Polychromatic418967fa.accept_20_7_2_18_1_5618 47 182 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 182 278 2 23 91 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 182 278
  (Polychromatic418967fa.accept_10_5_2_8_1_135 45 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 182 278 2 22 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 182 278 (accept_3_2 43 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 182 278 2 21 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 182 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 41 182 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 182 278 2 20 91 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 182 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 39 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 182 278 2 19 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 182 278 (accept_3_2 37 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 182 278 2 18 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 182 278 (Polychromatic418967fa.accept_10_5_2_8_1_135 35 182 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 182 278 2 17 91 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 182 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 33 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 182 278 2 16 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 182 278 (accept_3_2 31 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 182 278 2 15 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 182 278 (Polychromatic418967fa.accept_19_10_11_12_1_6114 29 182 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 182 278 2 14 91 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 182 278
  (Polychromatic418967fa.accept_17_10_12_6_1_4917 27 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 26 182 278 2 13 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 25 182 278 (accept_3_2 25 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 182 278 2 12 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 182 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 23 182 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 182 278 2 11 91 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 182 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 21 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 182 278 2 10 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 182 278 (accept_3_2 19 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 182 278 2 9 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 182 278 (Polychromatic418967fa.accept_18_17_2_8_1_6800 17 182 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 182 278 2 8 91 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 182 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 15 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 182 278 2 7 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 182 278 (accept_3_2 13 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 182 278 2 6 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 182 278 (Polychromatic418967fa.accept_17_11_12_6_1_6070 11 182 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 182 278 2 5 91 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 182 278
  (Polychromatic418967fa.accept_11_9_6_3_1_1668 9 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 182 278 2 4 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 182 278 (accept_3_2 7 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 182
  278 2 3 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  182 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 5 182 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 182 278 2 2 91 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 182 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 3 182 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 182 278 2 1 91 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 182 278 (accept_3_2 1 182 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 182
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 98
  181 278 (Eq.refl Bool.true) (allA_of_3_0 98 181 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 99 180 278
  (Eq.refl Bool.true) (allA_succ_of_gcd 98 180 278 2 49 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 180 278 (accept_3_2 97 180 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 96 180 278 2 48 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 95 180 278 (Polychromatic418967fa.accept_11_7_4_3_1_302 95 180 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 180 278 2 47 90 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 180 278
  (Polychromatic418967fa.accept_16_13_4_6_1_2322 93 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 180 278 2 46 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 180 278 (accept_3_2 91 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 180 278 2 45 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 180 278 (Polychromatic418967fa.accept_17_4_10_6_1_4869 89 180 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 180 278 2 44 90 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 180 278
  (Polychromatic418967fa.accept_22_21_4_14_1_11011 87 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 86 180 278 2 43 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 85 180 278 (accept_3_2 85 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 180 278 2 42 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 180 278 (Polychromatic418967fa.accept_16_3_4_6_1_6798 83 180 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 180 278 2 41 90 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 180 278
  (Polychromatic418967fa.accept_13_3_11_5_1_2348 81 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 180 278 2 40 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 180 278 (accept_3_2 79 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 180 278 2 39 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 180 278 (Polychromatic418967fa.accept_16_13_4_6_1_2322 77 180 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 180 278 2 38 90 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 180 278
  (Polychromatic418967fa.accept_16_11_4_6_1_4422 75 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 180 278 2 37 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 180 278 (accept_3_2 73 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 180 278 2 36 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 180 278 (Polychromatic418967fa.accept_13_6_11_5_1_133 71 180 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 180 278 2 35 90 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 180 278
  (Polychromatic418967fa.accept_16_5_4_6_1_3349 69 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 180 278 2 34 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 180 278 (accept_3_2 67 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 180 278 2 33 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 180 278 (Polychromatic418967fa.accept_22_21_4_14_1_11011 65 180 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 180 278 2 32 90 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 180 278
  (Polychromatic418967fa.accept_17_12_10_6_1_3691 63 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 62 180 278 2 31 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 61 180 278 (accept_3_2 61 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 180 278 2 30 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 180 278 (Polychromatic418967fa.accept_13_7_11_5_1_2302 59 180 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 180 278 2 29 90 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 180 278
  (Polychromatic418967fa.accept_21_15_12_5_1_9766 57 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 56 180 278 2 28 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 55 180 278 (accept_3_2 55 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 180 278 2 27 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 180 278 (Polychromatic418967fa.accept_16_5_4_6_1_3349 53 180 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 180 278 2 26 90 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 180 278
  (Polychromatic418967fa.accept_11_7_4_3_1_302 51 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 180 278 2 25 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 180 278 (accept_3_2 49 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 180 278 2 24 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 180 278 (Polychromatic418967fa.accept_22_3_4_14_1_14022 47 180 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 180 278 2 23 90 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 180 278
  (Polychromatic418967fa.accept_13_6_11_5_1_133 45 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 180 278 2 22 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 180 278 (accept_3_2 43 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 180 278 2 21 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 180 278 (Polychromatic418967fa.accept_19_3_9_12_1_6253 41 180 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 180 278 2 20 90 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 180 278
  (Polychromatic418967fa.accept_19_1_9_12_1_6207 39 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 180 278 2 19 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 180 278 (accept_3_2 37 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 180 278 2 18 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 180 278 (Polychromatic418967fa.accept_16_3_4_6_1_6798 35 180 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 180 278 2 17 90 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 180 278
  (Polychromatic418967fa.accept_13_7_11_5_1_2302 33 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 180 278 2 16 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 180 278 (accept_3_2 31 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 180 278 2 15 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 180 278 (Polychromatic418967fa.accept_11_7_4_3_1_302 29 180 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 180 278 2 14 90 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 180 278
  (Polychromatic418967fa.accept_16_11_4_6_1_4422 27 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 180 278 2 13 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 180 278 (accept_3_2 25 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 180 278 2 12 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 180 278 (Polychromatic418967fa.accept_25_23_5_3_1_17069 23 180 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 180 278 2 11 90 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 180 278
  (Polychromatic418967fa.accept_16_5_4_6_1_3349 21 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 180 278 2 10 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 180 278 (accept_3_2 19 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 180 278 2 9 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 180 278 (Polychromatic418967fa.accept_21_17_12_5_1_15677 17 180 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 180 278 2 8 90 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 180 278
  (Polychromatic418967fa.accept_21_15_12_5_1_9766 15 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 14 180 278 2 7 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 13 180 278 (accept_3_2 13 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 180 278 2 6 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 180 278 (Polychromatic418967fa.accept_16_11_4_6_1_4422 11 180 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 180 278 2 5 90 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 180 278
  (Polychromatic418967fa.accept_21_9_12_5_1_317 9 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 180 278 2 4 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 180 278 (accept_3_2 7 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 180
  278 2 3 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  180 278 (Polychromatic418967fa.accept_16_5_4_6_1_3349 5 180 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 180 278 2 2 90 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 180 278 (Polychromatic418967fa.accept_13_3_11_5_1_2348 3 180 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 180 278 2 1 90 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 180 278 (accept_3_2 1 180 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 180
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 100
  179 278 (Eq.refl Bool.true) (allA_succ_of_accept 99 179 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 99 179 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 179 278
  (Polychromatic418967fa.accept_16_2_3_6_1_3372 98 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 179 278 (accept_3_2 97 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 179 278 (Polychromatic418967fa.accept_15_6_14_8_1_245 96 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 179 278 (Polychromatic418967fa.accept_13_4_10_5_1_1644 95 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 179 278 (accept_3_2 94 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 93 179 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 179 278
  (Polychromatic418967fa.accept_7_1_4_5_1_35 92 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 179 278 (accept_3_2 91 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 179 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 90 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 89 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 179 278 (accept_3_2 88 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 179 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 87 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 179 278
  (Polychromatic418967fa.accept_7_2_4_5_1_313 86 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 179 278 (accept_3_2 85 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 179 278 (Polychromatic418967fa.accept_10_4_9_8_1_125 84 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 179 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 83 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 179 278 (accept_3_2 82 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 81 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 179 278
  (Polychromatic418967fa.accept_12_8_11_2_1_1277 80 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 179 278 (accept_3_2 79 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 179 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 78 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 77 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 179 278 (accept_3_2 76 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 179 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 75 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 179 278
  (Polychromatic418967fa.accept_10_4_9_8_1_125 74 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 179 278 (accept_3_2 73 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 179 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 72 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 179 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 71 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 179 278 (accept_3_2 70 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 69 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 179 278
  (Polychromatic418967fa.accept_12_8_11_2_1_1277 68 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 179 278 (accept_3_2 67 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 179 278 (Polychromatic418967fa.accept_15_6_14_8_1_245 66 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 65 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 179 278 (accept_3_2 64 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 179 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 179 278
  (Polychromatic418967fa.accept_7_6_4_5_1_314 62 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 179 278 (accept_3_2 61 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 179 278 (Polychromatic418967fa.accept_13_8_10_5_1_977 60 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 179 278 (Polychromatic418967fa.accept_16_11_3_6_1_4462 59 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 179 278 (accept_3_2 58 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 57 179 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 179 278
  (Polychromatic418967fa.accept_12_8_11_2_1_1277 56 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 179 278 (accept_3_2 55 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 179 278 (Polychromatic418967fa.accept_10_4_9_8_1_125 54 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 53 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 179 278 (accept_3_2 52 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 179 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 51 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 179 278
  (Polychromatic418967fa.accept_7_1_4_5_1_35 50 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 179 278 (accept_3_2 49 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 179 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 48 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 179 278 (Polychromatic418967fa.accept_10_7_9_8_1_1135 47 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 179 278 (accept_3_2 46 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 45 179 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 179 278
  (Polychromatic418967fa.accept_7_2_4_5_1_313 44 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 179 278 (accept_3_2 43 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 179 278 (Polychromatic418967fa.accept_17_8_9_6_1_7330 42 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 41 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 179 278 (accept_3_2 40 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 179 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 179 278
  (Polychromatic418967fa.accept_18_2_17_8_1_1893 38 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 179 278 (accept_3_2 37 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 179 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 36 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 179 278 (Polychromatic418967fa.accept_15_5_14_8_1_1376 35 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 179 278 (accept_3_2 34 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 33 179 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 179 278
  (Polychromatic418967fa.accept_12_8_11_2_1_1277 32 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 179 278 (accept_3_2 31 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 179 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 30 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 29 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 179 278 (accept_3_2 28 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 179 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 179 278
  (Polychromatic418967fa.accept_19_7_8_12_1_9107 26 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 179 278 (accept_3_2 25 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 179 278 (Polychromatic418967fa.accept_10_4_9_8_1_125 24 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 179 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 23 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 179 278 (accept_3_2 22 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 21 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 179 278
  (Polychromatic418967fa.accept_7_6_4_5_1_314 20 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 179 278 (accept_3_2 19 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 179 278 (Polychromatic418967fa.accept_16_2_3_6_1_3372 18 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 17 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 179 278 (accept_3_2 16 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 179 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 179 278
  (Polychromatic418967fa.accept_10_4_9_8_1_125 14 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 179 278 (accept_3_2 13 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 179 278 (Polychromatic418967fa.accept_21_12_11_5_1_6549 12 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 179 278 (Polychromatic418967fa.accept_10_1_9_8_1_123 11 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 179 278 (accept_3_2 10 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 9 179 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 179 278
  (Polychromatic418967fa.accept_7_1_4_5_1_35 8 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 179 278 (accept_3_2 7 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  179 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 6 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 179 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 5 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 179 278 (accept_3_2 4 179 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 179 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 179 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 179 278
  (Polychromatic418967fa.accept_7_2_4_5_1_313 2 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 179 278 (accept_3_2 1 179 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 179
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  101 178 278 (Eq.refl Bool.true) (allA_of_3_0 101 178 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 102 177
  278 (Eq.refl Bool.true) (allA_succ_of_accept 101 177 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 101 177 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 177 278 (accept_3_2 100 177 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 99
  177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 177 278
  (Polychromatic418967fa.accept_16_2_1_6_1_2342 98 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 177 278 (accept_3_2 97 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 177 278 (Polychromatic418967fa.accept_21_12_9_5_1_6547 96 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 95 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 177 278 (accept_3_2 94 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 177 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 93 177 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 177 278
  (Polychromatic418967fa.accept_9_2_6_8_1_321 92 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 177 278 (accept_3_2 91 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 177 278 (Polychromatic418967fa.accept_11_2_1_3_1_683 90 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 177 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 89 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 177 278 (accept_3_2 88 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 87 177 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 177 278
  (Polychromatic418967fa.accept_9_5_6_8_1_101 86 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 177 278 (accept_3_2 85 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 177 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 84 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 83 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 177 278 (accept_3_2 82 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 177 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 81 177 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 177 278
  (Polychromatic418967fa.accept_7_3_2_5_1_147 80 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 177 278 (accept_3_2 79 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 177 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 78 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 177 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 77 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 177 278 (accept_3_2 76 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 75 177 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 177 278
  (Polychromatic418967fa.accept_7_4_2_5_1_527 74 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 177 278 (accept_3_2 73 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 177 278 (Polychromatic418967fa.accept_19_15_6_12_1_7746 72 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 71 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 177 278 (accept_3_2 70 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 177 278 (Polychromatic418967fa.accept_10_9_7_8_1_1184 69 177 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 177 278
  (Polychromatic418967fa.accept_9_5_6_8_1_101 68 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 177 278 (accept_3_2 67 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 177 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 66 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 177 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 65 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 177 278 (accept_3_2 64 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 63 177 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 177 278
  (Polychromatic418967fa.accept_13_10_8_5_1_1616 62 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 177 278 (accept_3_2 61 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 177 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 60 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 59 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 177 278 (accept_3_2 58 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 177 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 57 177 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 177 278
  (Polychromatic418967fa.accept_9_2_6_8_1_321 56 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 177 278 (accept_3_2 55 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 177 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 54 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 177 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 53 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 177 278 (accept_3_2 52 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 51 177 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 177 278
  (Polychromatic418967fa.accept_9_5_6_8_1_101 50 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 177 278 (accept_3_2 49 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 177 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 48 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 47 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 177 278 (accept_3_2 46 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 177 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 45 177 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 177 278
  (Polychromatic418967fa.accept_23_21_16_2_1_17068 44 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 177 278 (accept_3_2 43 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 177 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 42 177 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 177 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 41 177 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 177 278 (accept_3_2 40 177 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 39
  177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 177 278
  (Polychromatic418967fa.accept_7_3_2_5_1_147 38 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 177 278 (accept_3_2 37 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 177 278 (Polychromatic418967fa.accept_13_10_8_5_1_1616 36 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 35 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 177 278 (accept_3_2 34 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 177 278 (Polychromatic418967fa.accept_15_3_12_8_1_738 33 177 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 177 278
  (Polychromatic418967fa.accept_7_4_2_5_1_527 32 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 177 278 (accept_3_2 31 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 177 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 30 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 177 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 29 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 177 278 (accept_3_2 28 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 27 177 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 177 278
  (Polychromatic418967fa.accept_15_11_12_8_1_739 26 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 177 278 (accept_3_2 25 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 177 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 24 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 23 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 177 278 (accept_3_2 22 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 177 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 21 177 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 177 278
  (Polychromatic418967fa.accept_9_2_6_8_1_321 20 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 177 278 (accept_3_2 19 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 177 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 18 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 177 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 17 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 177 278 (accept_3_2 16 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 15 177 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 177 278
  (Polychromatic418967fa.accept_9_5_6_8_1_101 14 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 177 278 (accept_3_2 13 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 177 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 12 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 11 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 177 278 (accept_3_2 10 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 177 278 (Polychromatic418967fa.accept_10_9_7_8_1_1184 9 177 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 177 278
  (Polychromatic418967fa.accept_19_8_6_12_1_13105 8 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 177 278 (accept_3_2 7 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  177 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 6 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 177 278 (Polychromatic418967fa.accept_6_5_3_2_1_68 5 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 177 278 (accept_3_2 4 177 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 177 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 3 177 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 177 278
  (Polychromatic418967fa.accept_9_2_6_8_1_321 2 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 177 278 (accept_3_2 1 177 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 177
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  103 176 278 (Eq.refl Bool.true) (allA_succ_of_gcd 102 176 278 2 51 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 176 278 (Polychromatic418967fa.accept_7_3_1_5_1_44
  101 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 176 278 2 50 88 139
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 176 278
  (Polychromatic418967fa.accept_19_4_5_12_1_3441 99 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 176 278 2 49 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 176 278 (accept_3_2 97 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 176 278 2 48 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 176 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 95 176 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 176 278 2 47 88 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 176 278
  (Polychromatic418967fa.accept_9_3_5_8_1_99 93 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 176 278 2 46 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 176 278 (accept_3_2 91 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 176 278 2 45 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 176 278 (Polychromatic418967fa.accept_12_5_8_2_1_309 89 176 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 176 278 2 44 88 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 176 278
  (Polychromatic418967fa.accept_7_3_1_5_1_44 87 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 176 278 2 43 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 176 278 (accept_3_2 85 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 176 278 2 42 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 176 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 83 176 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 176 278 2 41 88 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 176 278
  (Polychromatic418967fa.accept_7_4_1_5_1_540 81 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 176 278 2 40 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 176 278 (accept_3_2 79 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 176 278 2 39 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 176 278 (Polychromatic418967fa.accept_12_5_8_2_1_309 77 176 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 176 278 2 38 88 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 176 278
  (Polychromatic418967fa.accept_9_3_5_8_1_99 75 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 176 278 2 37 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 176 278 (accept_3_2 73 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 176 278 2 36 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 176 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 71 176 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 176 278 2 35 88 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 176 278
  (Polychromatic418967fa.accept_7_6_1_5_1_322 69 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 176 278 2 34 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 176 278 (accept_3_2 67 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 176 278 2 33 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 176 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 65 176 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 176 278 2 32 88 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 176 278
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 63 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 176 278 2 31 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 176 278 (accept_3_2 61 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 176 278 2 30 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 176 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 59 176 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 176 278 2 29 88 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 176 278
  (Polychromatic418967fa.accept_9_3_5_8_1_99 57 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 176 278 2 28 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 176 278 (accept_3_2 55 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 176 278 2 27 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 176 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 53 176 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 176 278 2 26 88 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 176 278
  (Polychromatic418967fa.accept_9_6_5_8_1_598 51 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 176 278 2 25 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 176 278 (accept_3_2 49 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 176 278 2 24 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 176 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 47 176 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 176 278 2 23 88 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 176 278
  (Polychromatic418967fa.accept_7_3_1_5_1_44 45 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 176 278 2 22 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 176 278 (accept_3_2 43 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 176 278 2 21 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 176 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 41 176 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 176 278 2 20 88 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 176 278
  (Polychromatic418967fa.accept_7_4_1_5_1_540 39 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 176 278 2 19 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 176 278 (accept_3_2 37 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 176 278 2 18 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 176 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 35 176 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 176 278 2 17 88 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 176 278
  (Polychromatic418967fa.accept_9_6_5_8_1_598 33 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 176 278 2 16 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 176 278 (accept_3_2 31 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 176 278 2 15 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 176 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 29 176 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 176 278 2 14 88 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 176 278
  (Polychromatic418967fa.accept_7_6_1_5_1_322 27 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 176 278 2 13 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 176 278 (accept_3_2 25 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 176 278 2 12 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 176 278 (Polychromatic418967fa.accept_10_3_6_8_1_1169 23 176 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 176 278 2 11 88 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 176 278
  (Polychromatic418967fa.accept_9_3_5_8_1_99 21 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 176 278 2 10 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 176 278 (accept_3_2 19 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 176 278 2 9 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 176 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 17 176 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 176 278 2 8 88 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 176 278
  (Polychromatic418967fa.accept_9_6_5_8_1_598 15 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 176 278 2 7 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 176 278 (accept_3_2 13 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 176 278 2 6 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 176 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 11 176 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 176 278 2 5 88 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 176 278
  (Polychromatic418967fa.accept_19_9_5_12_1_7728 9 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 176 278 2 4 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 176 278 (accept_3_2 7 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 176
  278 2 3 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  176 278 (Polychromatic418967fa.accept_12_5_8_2_1_309 5 176 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 176 278 2 2 88 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 176 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 3 176 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 176 278 2 1 88 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 176 278 (accept_3_2 1 176 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 176
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  104 175 278 (Eq.refl Bool.true) (allA_of_3_0 104 175 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 105 174
  278 (Eq.refl Bool.true) (allA_succ_of_gcd 104 174 278 2 52 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 174 278 (accept_3_2 103 174 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 102 174 278 2 51 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 101 174 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 101 174 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 174 278 2 50 87 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 174 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 99 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 174 278 2 49 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 174 278 (accept_3_2 97 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 174 278 2 48 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 174 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 95 174 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 174 278 2 47 87 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 174 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 93 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 174 278 2 46 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 174 278 (accept_3_2 91 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 174 278 2 45 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 174 278 (Polychromatic418967fa.accept_10_9_4_8_1_741 89 174 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 174 278 2 44 87 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 174 278
  (Polychromatic418967fa.accept_9_6_3_8_1_595 87 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 174 278 2 43 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 174 278 (accept_3_2 85 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 174 278 2 42 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 174 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 83 174 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 174 278 2 41 87 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 174 278
  (Polychromatic418967fa.accept_7_4_6_5_1_141 81 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 174 278 2 40 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 174 278 (accept_3_2 79 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 174 278 2 39 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 174 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 77 174 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 174 278 2 38 87 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 174 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 75 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 174 278 2 37 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 174 278 (accept_3_2 73 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 174 278 2 36 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 174 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 71 174 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 174 278 2 35 87 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 174 278
  (Polychromatic418967fa.accept_9_6_3_8_1_595 69 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 174 278 2 34 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 174 278 (accept_3_2 67 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 174 278 2 33 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 174 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 65 174 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 174 278 2 32 87 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 174 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 63 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 174 278 2 31 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 174 278 (accept_3_2 61 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 174 278 2 30 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 174 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 59 174 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 174 278 2 29 87 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 174 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 57 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 174 278 2 28 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 174 278 (accept_3_2 55 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 174 278 2 27 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 174 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 53 174 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 174 278 2 26 87 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 174 278
  (Polychromatic418967fa.accept_9_6_3_8_1_595 51 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 174 278 2 25 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 174 278 (accept_3_2 49 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 174 278 2 24 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 174 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 47 174 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 174 278 2 23 87 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 174 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 45 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 174 278 2 22 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 174 278 (accept_3_2 43 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 174 278 2 21 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 174 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 41 174 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 174 278 2 20 87 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 174 278
  (Polychromatic418967fa.accept_7_4_6_5_1_141 39 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 174 278 2 19 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 174 278 (accept_3_2 37 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 174 278 2 18 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 174 278 (Polychromatic418967fa.accept_23_12_13_2_1_17067 35 174 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 174 278 2 17 87 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 174 278
  (Polychromatic418967fa.accept_9_6_3_8_1_595 33 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 174 278 2 16 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 174 278 (accept_3_2 31 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 174 278 2 15 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 174 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 29 174 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 174 278 2 14 87 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 174 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 27 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 174 278 2 13 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 174 278 (accept_3_2 25 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 174 278 2 12 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 174 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 23 174 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 174 278 2 11 87 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 174 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 21 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 174 278 2 10 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 174 278 (accept_3_2 19 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 174 278 2 9 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 174 278 (Polychromatic418967fa.accept_11_6_9_3_1_1103 17 174 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 174 278 2 8 87 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 174 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 15 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 174 278 2 7 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 174 278 (accept_3_2 13 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 174 278 2 6 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 174 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 11 174 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 174 278 2 5 87 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 174 278
  (Polychromatic418967fa.accept_10_9_4_8_1_741 9 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 174 278 2 4 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 174 278 (accept_3_2 7 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 174
  278 2 3 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  174 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 5 174 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 174 278 2 2 87 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 174 278 (Polychromatic418967fa.accept_12_3_6_2_1_747 3 174 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 174 278 2 1 87 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 174 278 (accept_3_2 1 174 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 174
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 106 173 278 (Eq.refl Bool.true) (allA_succ_of_accept 105 173 278
  (Polychromatic418967fa.accept_6_3_5_2_1_12 105 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 173 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 104 173 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 173 278 (accept_3_2 103 173 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 173 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 102 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 173 278
  (Polychromatic418967fa.accept_10_1_3_8_1_136 101 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 173 278 (accept_3_2 100 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 173 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 99 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 173 278 (Polychromatic418967fa.accept_19_3_2_12_1_13118 98 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 173 278 (accept_3_2 97 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 173 278 (Polychromatic418967fa.accept_9_6_2_8_1_592 96 173 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 173 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 95 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 173 278 (accept_3_2 94 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 173 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 93 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 173 278 (Polychromatic418967fa.accept_12_8_5_2_1_746 92 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 173 278 (accept_3_2 91 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 173 278 (Polychromatic418967fa.accept_13_12_4_5_1_1637 90 173
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 173 278
  (Polychromatic418967fa.accept_16_9_13_6_1_2334 89 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 173 278 (accept_3_2 88 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 173 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 87 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 173 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 86 173 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 173 278 (accept_3_2 85 173 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 173 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 84 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 173 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 83 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 173 278 (accept_3_2 82 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 173 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 81 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 173 278 (Polychromatic418967fa.accept_12_8_5_2_1_746 80 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 173 278 (accept_3_2 79 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 173 278 (Polychromatic418967fa.accept_9_6_2_8_1_592 78 173 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 173 278
  (Polychromatic418967fa.accept_9_5_2_8_1_109 77 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 173 278 (accept_3_2 76 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 173 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 75 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 173 278 (Polychromatic418967fa.accept_13_9_4_5_1_1651 74 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 173 278 (accept_3_2 73 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 173 278 (Polychromatic418967fa.accept_11_6_8_3_1_2236 72 173
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 173 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 71 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 173 278 (accept_3_2 70 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 173 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 69 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 173 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 68 173 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 173 278 (accept_3_2 67 173 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 173 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 66 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 173 278
  (Polychromatic418967fa.accept_10_5_3_8_1_1165 65 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 173 278 (accept_3_2 64 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 173 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 63 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 173 278 (Polychromatic418967fa.accept_13_10_4_5_1_2331 62 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 173 278 (accept_3_2 61 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 173 278 (Polychromatic418967fa.accept_9_6_2_8_1_592 60 173 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 173 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 59 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 173 278 (accept_3_2 58 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 173 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 173 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 56 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 173 278 (accept_3_2 55 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 173 278 (Polychromatic418967fa.accept_13_2_4_5_1_3152 54 173
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 173 278
  (Polychromatic418967fa.accept_13_1_4_5_1_113 53 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 173 278 (accept_3_2 52 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 173 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 51 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 173 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 50 173 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 173 278 (accept_3_2 49 173 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 173 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 48 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 173 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 47 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 173 278 (accept_3_2 46 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 173 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 173 278 (Polychromatic418967fa.accept_12_8_5_2_1_746 44 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 173 278 (accept_3_2 43 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 173 278 (Polychromatic418967fa.accept_9_6_2_8_1_592 42 173 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 173 278
  (Polychromatic418967fa.accept_9_5_2_8_1_109 41 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 173 278 (accept_3_2 40 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 173 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 39 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 173 278 (Polychromatic418967fa.accept_11_5_8_3_1_66 38 173 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 173 278 (accept_3_2 37 173 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 173 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 36 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 173 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 35 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 173 278 (accept_3_2 34 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 173 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 173 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 32 173 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 173 278 (accept_3_2 31 173 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 173 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 30 173 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 173 278
  (Polychromatic418967fa.accept_19_10_2_12_1_6242 29 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 173 278 (accept_3_2 28 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 173 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 27 173 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 173 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 26 173
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 173 278 (accept_3_2 25 173
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 173 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 24 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 173 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 23 173 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 173 278 (accept_3_2 22 173 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 173 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 173 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 173 278 (Polychromatic418967fa.accept_12_8_5_2_1_746
  20 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 173 278 (accept_3_2 19
  173 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 173 278
  (Polychromatic418967fa.accept_17_1_3_6_1_3672 18 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 173 278 (Polychromatic418967fa.accept_11_6_8_3_1_2236 17 173 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 173 278 (accept_3_2 16 173 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 173 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 15 173 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 173 278 (Polychromatic418967fa.accept_9_5_2_8_1_109
  14 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 173 278 (accept_3_2 13
  173 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 173 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 12 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 173 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 11 173 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 173 278 (accept_3_2 10 173 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 173 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 173 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 173 278 (Polychromatic418967fa.accept_12_8_5_2_1_746 8
  173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 173 278 (accept_3_2 7 173
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 173 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 6 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 173 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 5 173 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 173 278 (accept_3_2 4 173 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 173 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 3 173 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 173 278 (Polychromatic418967fa.accept_13_2_4_5_1_3152
  2 173 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 173 278 (accept_3_2 1
  173 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 173
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 107 172 278 (Eq.refl Bool.true) (allA_of_3_0 107 172 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 108 171 278 (Eq.refl Bool.true) (allA_succ_of_accept 107 171 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 107 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 171 278 (accept_3_2 106 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 171 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 105 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 171 278 (Polychromatic418967fa.accept_15_14_6_8_1_1410 104 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 171 278 (accept_3_2 103 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 171 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 102 171
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 171 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 101 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 171 278 (accept_3_2 100 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 171 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 99 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 171 278 (Polychromatic418967fa.accept_13_7_2_5_1_2344 98 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 171 278 (accept_3_2 97 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 171 278 (Polychromatic418967fa.accept_11_8_6_3_1_661 96 171
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 171 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 95 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 171 278 (accept_3_2 94 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 171 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 93 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 171 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 92 171 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 171 278 (accept_3_2 91 171 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 171 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 90 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 171 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 89 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 171 278 (accept_3_2 88 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 171 278 (Polychromatic418967fa.accept_13_9_2_5_1_2310 87 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 171 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 86 171 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 171 278 (accept_3_2 85 171 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 171 278 (Polychromatic418967fa.accept_16_4_11_6_1_5591 84 171 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 171 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 83 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 171 278 (accept_3_2 82 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 171 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 81 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 171 278 (Polychromatic418967fa.accept_17_12_1_6_1_3680 80 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 171 278 (accept_3_2 79 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 171 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 78 171 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 171 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 77 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 171 278 (accept_3_2 76 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 171 278 (Polychromatic418967fa.accept_11_9_6_3_1_1668 75 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 171 278 (Polychromatic418967fa.accept_11_8_6_3_1_661 74 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 171 278 (accept_3_2 73 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 171 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 72 171 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 171 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 71 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 171 278 (accept_3_2 70 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 171 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 69 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 171 278 (Polychromatic418967fa.accept_13_3_2_5_1_1632 68 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 171 278 (accept_3_2 67 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 171 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 66 171
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 171 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 65 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 171 278 (accept_3_2 64 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 171 278 (Polychromatic418967fa.accept_10_3_1_8_1_132 63 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 171 278 (Polychromatic418967fa.accept_13_10_2_5_1_1633 62 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 171 278 (accept_3_2 61 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 171 278 (Polychromatic418967fa.accept_18_6_9_8_1_6812 60 171
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 171 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 59 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 171 278 (accept_3_2 58 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 171 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 57 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 171 278 (Polychromatic418967fa.accept_13_4_2_5_1_4045 56 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 171 278 (accept_3_2 55 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 171 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 54 171
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 171 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 53 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 171 278 (accept_3_2 52 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 171 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 51 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 171 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 50 171 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 171 278 (accept_3_2 49 171 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 171 278 (Polychromatic418967fa.accept_13_9_2_5_1_2310 48 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 171 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 47 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 171 278 (accept_3_2 46 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 171 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 45 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 171 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 44 171 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 171 278 (accept_3_2 43 171 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 171 278 (Polychromatic418967fa.accept_11_9_6_3_1_1668 42 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 171 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 41 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 171 278 (accept_3_2 40 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 171 278 (Polychromatic418967fa.accept_10_9_1_8_1_755 39 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 171 278 (Polychromatic418967fa.accept_13_12_2_5_1_1634 38 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 171 278 (accept_3_2 37 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 171 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 36 171 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 171 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 35 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 171 278 (accept_3_2 34 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 171 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 33 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 171 278 (Polychromatic418967fa.accept_15_2_6_8_1_754 32 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 171 278 (accept_3_2 31 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 171 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 30 171 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 171 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 29 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 171 278 (accept_3_2 28 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 171 278 (Polychromatic418967fa.accept_20_7_11_18_1_7117 27 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 171 278 (Polychromatic418967fa.accept_27_26_9_8_1_15173 26 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 171 278 (accept_3_2 25 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 171 278 (Polychromatic418967fa.accept_18_6_9_8_1_6812 24 171
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 171 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 23 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 171 278 (accept_3_2 22 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 171 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 21 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 171 278 (Polychromatic418967fa.accept_11_9_6_3_1_1668 20 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 171 278 (accept_3_2 19 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 171 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 18 171
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 171 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 17 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 171 278 (accept_3_2 16 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 171 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 15 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 171 278 (Polychromatic418967fa.accept_15_14_6_8_1_1410 14 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 171 278 (accept_3_2 13 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 171 278 (Polychromatic418967fa.accept_13_12_2_5_1_1634 12 171
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 171 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 11 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 171 278 (accept_3_2 10 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  171 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 9 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 171 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 8 171 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 171 278 (accept_3_2 7 171 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 171 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 6 171 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 171 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 5 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 171 278 (accept_3_2 4 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  171 278 (Polychromatic418967fa.accept_10_3_1_8_1_132 3 171 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 171 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 2 171 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 171 278 (accept_3_2 1 171 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 171
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 109 170 278 (Eq.refl Bool.true) (allA_succ_of_gcd 108 170 278 2 54 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 170 278
  (Polychromatic418967fa.accept_11_8_5_3_1_694 107 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 170 278 2 53 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 105 170 278 (Polychromatic418967fa.accept_14_7_2_12_1_1430 105 170 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 170 278 2 52 85 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 170 278 (accept_3_2 103 170 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 170 278 2 51 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 170 278
  (Polychromatic418967fa.accept_7_3_2_5_1_147 101 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 170 278 2 50 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 170 278 (Polychromatic418967fa.accept_13_8_1_5_1_3176 99 170 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 170 278 2 49 85 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 170 278 (accept_3_2 97 170 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 170 278 2 48 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 170 278
  (Polychromatic418967fa.accept_7_4_2_5_1_527 95 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 170 278 2 47 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 170 278 (Polychromatic418967fa.accept_15_3_5_8_1_1387 93 170 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 170 278 2 46 85 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 170 278 (accept_3_2 91 170 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 170 278 2 45 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 170 278
  (Polychromatic418967fa.accept_15_14_5_8_1_3175 89 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 88 170 278 2 44 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 87 170 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 87 170 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 170 278 2 43 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 170 278 (accept_3_2 85 170 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 170 278 2 42 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 170 278
  (Polychromatic418967fa.accept_19_7_18_12_1_3427 83 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 82 170 278 2 41 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 81 170 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 81 170 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 170 278 2 40 85 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 170 278 (accept_3_2 79 170 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 170 278 2 39 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 170 278
  (Polychromatic418967fa.accept_13_12_1_5_1_1650 77 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 170 278 2 38 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 170 278 (Polychromatic418967fa.accept_20_15_10_18_1_8658 75 170 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 170 278 2 37 85 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 170 278 (accept_3_2 73 170 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 170 278 2 36 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 170 278
  (Polychromatic418967fa.accept_13_6_1_5_1_3988 71 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 70 170 278 2 35 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 69 170 278 (Polychromatic418967fa.accept_13_4_1_5_1_1628 69 170 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 68 170 278 2 34 85 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 67 170 278 (accept_3_2 67 170 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 66 170 278 2 33 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 65 170 278
  (Polychromatic418967fa.accept_20_5_10_18_1_5622 65 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 64 170 278 2 32 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 63 170 278 (Polychromatic418967fa.accept_11_8_5_3_1_694 63 170 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 62 170 278 2 31 85 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 61 170 278 (accept_3_2 61 170 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 60 170 278 2 30 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 59 170 278
  (Polychromatic418967fa.accept_7_3_2_5_1_147 59 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 58 170 278 2 29 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 57 170 278 (Polychromatic418967fa.accept_15_12_5_8_1_5247 57 170 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 56 170 278 2 28 85 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 55 170 278 (accept_3_2 55 170 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 54 170 278 2 27 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 53 170 278
  (Polychromatic418967fa.accept_7_4_2_5_1_527 53 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 52 170 278 2 26 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 51 170 278 (Polychromatic418967fa.accept_13_12_1_5_1_1650 51 170 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 50 170 278 2 25 85 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 49 170 278 (accept_3_2 49 170 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 48 170 278 2 24 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 47 170 278
  (Polychromatic418967fa.accept_13_8_1_5_1_3176 47 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 46 170 278 2 23 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 45 170 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 45 170 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 170 278 2 22 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 170 278 (accept_3_2 43 170 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 42 170 278 2 21 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 41 170 278 (Polychromatic418967fa.accept_11_8_5_3_1_694
  41 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 170 278 2 20 85 139
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 170 278
  (Polychromatic418967fa.accept_7_4_2_5_1_527 39 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 170 278 2 19 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 170 278 (accept_3_2 37 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 170 278 2 18 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 170 278 (Polychromatic418967fa.accept_13_9_1_5_1_964 35 170 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 170 278 2 17 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 170 278
  (Polychromatic418967fa.accept_15_3_5_8_1_1387 33 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 170 278 2 16 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 170 278 (accept_3_2 31 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 170 278 2 15 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 170 278 (Polychromatic418967fa.accept_13_3_1_5_1_499 29 170 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 170 278 2 14 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 170 278
  (Polychromatic418967fa.accept_15_12_5_8_1_5247 27 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 170 278 2 13 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 170 278 (accept_3_2 25 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 170 278 2 12 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 170 278 (Polychromatic418967fa.accept_25_23_20_3_1_17066 23 170 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 170 278 2 11 85 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 170 278
  (Polychromatic418967fa.accept_13_8_1_5_1_3176 21 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 170 278 2 10 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 170 278 (accept_3_2 19 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 170 278 2 9 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 170 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 17 170 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 170 278 2 8 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 170 278
  (Polychromatic418967fa.accept_19_15_18_12_1_6180 15 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 14 170 278 2 7 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 13 170 278 (accept_3_2 13 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 170 278 2 6 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 170 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 11 170 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 170 278 2 5 85 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 170 278
  (Polychromatic418967fa.accept_13_9_1_5_1_964 9 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 170 278 2 4 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 170 278 (accept_3_2 7 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 170
  278 2 3 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  170 278 (Polychromatic418967fa.accept_20_5_10_18_1_5622 5 170 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 170 278 2 2 85 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 170 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 3 170 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 170 278 2 1 85 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 170 278 (accept_3_2 1 170 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 170
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 110 169 278 (Eq.refl Bool.true) (allA_of_3_0 110 169 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 111 168 278 (Eq.refl Bool.true) (allA_succ_of_gcd 110 168 278 2 55 84 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 168 278 (accept_3_2 109 168 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 168 278 2 54 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 168 278
  (Polychromatic418967fa.accept_23_15_7_2_1_12316 107 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 106 168 278 2 53 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 105 168 278 (Polychromatic418967fa.accept_13_1_12_5_1_1601 105 168 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 168 278 2 52 84 139 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 168 278 (accept_3_2
  103 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 168 278 2 51 84 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 168 278
  (Polychromatic418967fa.accept_9_2_6_8_1_321 101 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 168 278 2 50 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 168 278 (Polychromatic418967fa.accept_13_8_12_5_1_1604 99 168 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 168 278 2 49 84 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 168 278 (accept_3_2 97 168 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 168 278 2 48 84 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 168 278
  (Polychromatic418967fa.accept_9_5_6_8_1_101 95 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 168 278 2 47 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 168 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 93 168 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 168 278 2 46 84 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 168 278 (accept_3_2 91 168 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 168 278 2 45 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 168 278
  (Polychromatic418967fa.accept_19_13_16_12_1_6096 89 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 88 168 278 2 44 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 87 168 278 (Polychromatic418967fa.accept_15_12_3_8_1_5245 87 168 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 86 168 278 2 43 84 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 85 168 278 (accept_3_2 85 168 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 84 168 278 2 42 84 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 83 168 278
  (Polychromatic418967fa.accept_9_2_6_8_1_321 83 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 82 168 278 2 41 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 81 168 278 (Polychromatic418967fa.accept_18_9_6_8_1_2989 81 168 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 80 168 278 2 40 84 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 79 168 278 (accept_3_2 79 168 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 78 168 278 2 39 84 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 77 168 278
  (Polychromatic418967fa.accept_9_5_6_8_1_101 77 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 76 168 278 2 38 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 75 168 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 75 168 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 74 168 278 2 37 84 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 73 168 278 (accept_3_2 73 168 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 72 168 278 2 36 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 71 168 278 (Polychromatic418967fa.accept_13_6_12_5_1_2304
  71 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 168 278 2 35 84 139
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 168 278
  (Polychromatic418967fa.accept_13_4_12_5_1_476 69 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 168 278 2 34 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 168 278 (accept_3_2 67 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 168 278 2 33 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 168 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 65 168 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 168 278 2 32 84 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 168 278
  (Polychromatic418967fa.accept_18_9_6_8_1_2989 63 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 168 278 2 31 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 168 278 (accept_3_2 61 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 168 278 2 30 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 168 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 59 168 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 168 278 2 29 84 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 168 278
  (Polychromatic418967fa.accept_9_3_6_8_1_308 57 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 168 278 2 28 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 168 278 (accept_3_2 55 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 168 278 2 27 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 168 278 (Polychromatic418967fa.accept_13_1_12_5_1_1601 53 168 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 168 278 2 26 84 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 168 278
  (Polychromatic418967fa.accept_19_13_16_12_1_6096 51 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 50 168 278 2 25 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 49 168 278 (accept_3_2 49 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 168 278 2 24 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 168 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 47 168 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 168 278 2 23 84 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 168 278
  (Polychromatic418967fa.accept_13_6_12_5_1_2304 45 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 168 278 2 22 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 168 278 (accept_3_2 43 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 168 278 2 21 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 168 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 41 168 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 168 278 2 20 84 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 168 278
  (Polychromatic418967fa.accept_9_3_6_8_1_308 39 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 168 278 2 19 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 168 278 (accept_3_2 37 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 168 278 2 18 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 168 278 (Polychromatic418967fa.accept_15_5_3_8_1_748 35 168 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 168 278 2 17 84 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 168 278
  (Polychromatic418967fa.accept_13_7_12_5_1_1603 33 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 168 278 2 16 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 168 278 (accept_3_2 31 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 168 278 2 15 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 168 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 29 168 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 168 278 2 14 84 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 168 278
  (Polychromatic418967fa.accept_13_1_12_5_1_1601 27 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 168 278 2 13 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 168 278 (accept_3_2 25 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 168 278 2 12 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 168 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 23 168 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 168 278 2 11 84 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 168 278
  (Polychromatic418967fa.accept_9_3_6_8_1_308 21 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 168 278 2 10 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 168 278 (accept_3_2 19 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 168 278 2 9 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 168 278 (Polychromatic418967fa.accept_13_4_12_5_1_476 17 168 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 168 278 2 8 84 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 168 278
  (Polychromatic418967fa.accept_13_2_12_5_1_1602 15 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 168 278 2 7 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 168 278 (accept_3_2 13 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 168 278 2 6 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 168 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 11 168 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 168 278 2 5 84 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 168 278
  (Polychromatic418967fa.accept_15_9_3_8_1_3155 9 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 168 278 2 4 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 168 278 (accept_3_2 7 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 168
  278 2 3 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  168 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 5 168 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 168 278 2 2 84 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 168 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 3 168 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 168 278 2 1 84 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 168 278 (accept_3_2 1 168 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 168
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 112 167 278 (Eq.refl Bool.true) (allA_succ_of_accept 111 167 278
  (Polychromatic418967fa.accept_6_3_5_2_1_12 111 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 167 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 110 167 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 167 278 (accept_3_2 109 167 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 108 167 278 (Polychromatic418967fa.accept_25_8_17_3_1_17065 108 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 167 278
  (Polychromatic418967fa.accept_13_3_11_5_1_2348 107 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 106 167 278 (accept_3_2 106 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 105 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 105 167 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 167 278 (Polychromatic418967fa.accept_12_8_11_2_1_1277 104
  167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 167 278 (accept_3_2 103
  167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 167 278
  (Polychromatic418967fa.accept_7_4_6_5_1_141 102 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 101 167 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 167 278 (accept_3_2 100 167 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 167 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 99 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 167 278
  (Polychromatic418967fa.accept_13_7_11_5_1_2302 98 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 167 278 (accept_3_2 97 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 167 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 96 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 167 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 95 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 167 278 (accept_3_2 94 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 93 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 167 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 92 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 167 278 (accept_3_2 91 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 167 278 (Polychromatic418967fa.accept_14_6_13_12_1_810 90 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 89 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 167 278 (accept_3_2 88 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 167 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 87 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 167 278
  (Polychromatic418967fa.accept_18_14_5_8_1_1880 86 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 167 278 (accept_3_2 85 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 167 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 84 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 167 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 83 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 167 278 (accept_3_2 82 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 81 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 167 278
  (Polychromatic418967fa.accept_12_8_11_2_1_1277 80 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 167 278 (accept_3_2 79 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 167 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 78 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 77 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 167 278 (accept_3_2 76 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 167 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 75 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 167 278
  (Polychromatic418967fa.accept_7_4_6_5_1_141 74 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 167 278 (accept_3_2 73 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 167 278 (Polychromatic418967fa.accept_13_7_11_5_1_2302 72 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 167 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 71 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 167 278 (accept_3_2 70 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 69 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 167 278
  (Polychromatic418967fa.accept_12_8_11_2_1_1277 68 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 167 278 (accept_3_2 67 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 167 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 66 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 65 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 167 278 (accept_3_2 64 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 167 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 167 278
  (Polychromatic418967fa.accept_14_6_13_12_1_810 62 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 167 278 (accept_3_2 61 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 167 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 60 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 167 278 (Polychromatic418967fa.accept_10_9_7_8_1_1184 59 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 167 278 (accept_3_2 58 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 57 167 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 167 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 56 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 167 278 (accept_3_2 55 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 167 278 (Polychromatic418967fa.accept_15_9_2_8_1_1379 54 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 53 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 167 278 (accept_3_2 52 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 167 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 51 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 167 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 50 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 167 278 (accept_3_2 49 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 167 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 48 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 167 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 47 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 167 278 (accept_3_2 46 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 45 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 167 278
  (Polychromatic418967fa.accept_12_8_11_2_1_1277 44 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 167 278 (accept_3_2 43 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 167 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 42 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 41 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 167 278 (accept_3_2 40 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 167 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 167 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 38 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 167 278 (accept_3_2 37 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 167 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 36 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 167 278 (Polychromatic418967fa.accept_10_5_7_8_1_1176 35 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 167 278 (accept_3_2 34 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 33 167 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 167 278
  (Polychromatic418967fa.accept_7_4_6_5_1_141 32 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 167 278 (accept_3_2 31 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 167 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 30 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 29 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 167 278 (accept_3_2 28 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 167 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 167 278
  (Polychromatic418967fa.accept_19_7_15_12_1_4800 26 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 167 278 (accept_3_2 25 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 167 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 24 167 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 167 278 (Polychromatic418967fa.accept_11_1_2_3_1_688 23 167
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 167 278 (accept_3_2 22 167
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3
  21 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 167 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 20 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 167 278 (accept_3_2 19 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 167 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 18 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 17 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 167 278 (accept_3_2 16 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 167 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 167 278
  (Polychromatic418967fa.accept_18_14_5_8_1_1880 14 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 167 278 (accept_3_2 13 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 167 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 12 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 167 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 11 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 167 278 (accept_3_2 10 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 9 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 167 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 8 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 167 278 (accept_3_2 7 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  167 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 6 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 167 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 5 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 167 278 (accept_3_2 4 167 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 167 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 167 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 167 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 2 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 167 278 (accept_3_2 1 167 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 167
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 113 166 278 (Eq.refl Bool.true) (allA_of_3_0 113 166 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 114 165 278 (Eq.refl Bool.true) (allA_succ_of_accept 113 165 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 113 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 165 278 (accept_3_2 112 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 165 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 111 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 165 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 110 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 165 278 (accept_3_2 109 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 165 278 (Polychromatic418967fa.accept_13_4_9_5_1_1641 108 165
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 165 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 107 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 165 278 (accept_3_2 106 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 165 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 105 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 165 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 104 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 165 278 (accept_3_2 103 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 165 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 102 165
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 165 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 101 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 165 278 (accept_3_2 100 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 165 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 99 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 165 278 (Polychromatic418967fa.accept_19_3_13_12_1_10525 98 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 165 278 (accept_3_2 97 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 165 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 96 165 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 165 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 95 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 165 278 (accept_3_2 94 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 165 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 93 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 165 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 92 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 165 278 (accept_3_2 91 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 165 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 90 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 165 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 89 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 165 278 (accept_3_2 88 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 165 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 87 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 165 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 86 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 165 278 (accept_3_2 85 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 165 278 (Polychromatic418967fa.accept_16_4_5_6_1_8071 84 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 165 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 83 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 165 278 (accept_3_2 82 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 165 278 (Polychromatic418967fa.accept_13_3_9_5_1_2340 81 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 165 278 (Polychromatic418967fa.accept_13_2_9_5_1_959 80 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 165 278 (accept_3_2 79 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 165 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 78 165 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 165 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 77 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 165 278 (accept_3_2 76 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 165 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 75 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 165 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 74 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 165 278 (accept_3_2 73 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 165 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 72 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 165 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 71 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 165 278 (accept_3_2 70 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 165 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 69 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 165 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 68 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 165 278 (accept_3_2 67 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 165 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 66 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 165 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 65 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 165 278 (accept_3_2 64 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 165 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 63 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 165 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 62 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 165 278 (accept_3_2 61 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 165 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 60 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 165 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 59 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 165 278 (accept_3_2 58 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 165 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 57 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 165 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 56 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 165 278 (accept_3_2 55 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 165 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 54 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 165 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 53 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 165 278 (accept_3_2 52 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 165 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 51 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 165 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 50 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 165 278 (accept_3_2 49 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 165 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 48 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 165 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 47 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 165 278 (accept_3_2 46 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 165 278 (Polychromatic418967fa.accept_17_11_12_6_1_6070 45 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 165 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 44 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 165 278 (accept_3_2 43 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 165 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 42 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 165 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 41 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 165 278 (accept_3_2 40 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 165 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 39 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 165 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 38 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 165 278 (accept_3_2 37 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 165 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 36 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 165 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 35 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 165 278 (accept_3_2 34 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 165 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 33 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 165 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 32 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 165 278 (accept_3_2 31 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 165 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 30 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 165 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 29 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 165 278 (accept_3_2 28 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 165 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 27 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 165 278 (Polychromatic418967fa.accept_29_26_20_17_1_17049 26 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 165 278 (accept_3_2 25 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 165 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 24 165 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 165 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 23 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 165 278 (accept_3_2 22 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 165 278 (Polychromatic418967fa.accept_22_21_11_14_1_17064 21 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 20 165 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 20 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 165 278 (accept_3_2 19 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 165 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 18 165
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 165 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 17 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 165 278 (accept_3_2 16 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 165 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 15 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 165 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 14 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 165 278 (accept_3_2 13 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 165 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 12 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 165 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 11 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 165 278 (accept_3_2 10 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  165 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 9 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 165 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 8 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 165 278 (accept_3_2 7 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 165 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 6 165 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 165 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 5 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 165 278 (accept_3_2 4 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  165 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 3 165 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 165 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 2 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 165 278 (accept_3_2 1 165 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 165
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 115 164 278 (Eq.refl Bool.true) (allA_succ_of_gcd 114 164 278 2 57 82 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 164 278
  (Polychromatic418967fa.accept_7_1_3_5_1_33 113 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 164 278 2 56 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 164 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 111 164 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 164 278 2 55 82 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 164 278 (accept_3_2 109 164 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 164 278 2 54 82 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 164 278
  (Polychromatic418967fa.accept_7_2_3_5_1_34 107 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 164 278 2 53 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 105 164 278 (Polychromatic418967fa.accept_9_6_2_8_1_592 105 164 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 164 278 2 52 82 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 164 278 (accept_3_2 103 164 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 164 278 2 51 82 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 164 278
  (Polychromatic418967fa.accept_12_5_8_2_1_309 101 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 164 278 2 50 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 164 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 99 164 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 164 278 2 49 82 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 164 278 (accept_3_2 97 164 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 164 278 2 48 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 164 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 95
  164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 164 278 2 47 82 139 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 164 278
  (Polychromatic418967fa.accept_7_2_3_5_1_34 93 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 164 278 2 46 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 164 278 (accept_3_2 91 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 164 278 2 45 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 164 278 (Polychromatic418967fa.accept_10_9_4_8_1_741 89 164 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 164 278 2 44 82 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 164 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 87 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 164 278 2 43 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 164 278 (accept_3_2 85 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 164 278 2 42 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 164 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 83 164 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 164 278 2 41 82 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 164 278
  (Polychromatic418967fa.accept_13_3_8_5_1_974 81 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 164 278 2 40 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 164 278 (accept_3_2 79 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 164 278 2 39 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 164 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 77 164 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 164 278 2 38 82 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 164 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 75 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 164 278 2 37 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 164 278 (accept_3_2 73 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 164 278 2 36 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 164 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 71 164 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 164 278 2 35 82 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 164 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 69 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 164 278 2 34 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 164 278 (accept_3_2 67 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 164 278 2 33 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 164 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 65 164 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 164 278 2 32 82 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 164 278
  (Polychromatic418967fa.accept_17_12_11_6_1_3729 63 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 62 164 278 2 31 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 61 164 278 (accept_3_2 61 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 164 278 2 30 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 164 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 59 164 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 164 278 2 29 82 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 164 278
  (Polychromatic418967fa.accept_7_1_3_5_1_33 57 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 164 278 2 28 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 164 278 (accept_3_2 55 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 164 278 2 27 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 164 278 (Polychromatic418967fa.accept_12_5_8_2_1_309 53 164 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 164 278 2 26 82 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 164 278
  (Polychromatic418967fa.accept_7_2_3_5_1_34 51 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 164 278 2 25 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 164 278 (accept_3_2 49 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 164 278 2 24 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 164 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 47 164 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 164 278 2 23 82 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 164 278
  (Polychromatic418967fa.accept_16_13_4_6_1_2322 45 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 164 278 2 22 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 164 278 (accept_3_2 43 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 164 278 2 21 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 164 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 41 164 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 164 278 2 20 82 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 164 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 39 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 164 278 2 19 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 164 278 (accept_3_2 37 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 164 278 2 18 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 164 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 35 164 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 164 278 2 17 82 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 164 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 33 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 164 278 2 16 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 164 278 (accept_3_2 31 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 164 278 2 15 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 164 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 29 164 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 164 278 2 14 82 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 164 278
  (Polychromatic418967fa.accept_13_1_8_5_1_2315 27 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 164 278 2 13 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 164 278 (accept_3_2 25 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 164 278 2 12 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 164 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 23 164 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 164 278 2 11 82 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 164 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 21 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 164 278 2 10 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 164 278 (accept_3_2 19 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 164 278 2 9 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 164 278 (Polychromatic418967fa.accept_12_5_8_2_1_309 17 164 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 164 278 2 8 82 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 164 278
  (Polychromatic418967fa.accept_7_1_3_5_1_33 15 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 164 278 2 7 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 164 278 (accept_3_2 13 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 164 278 2 6 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 164 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 11 164 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 164 278 2 5 82 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 164 278
  (Polychromatic418967fa.accept_7_2_3_5_1_34 9 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 164 278 2 4 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 164 278 (accept_3_2 7 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 164
  278 2 3 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  164 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 5 164 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 164 278 2 2 82 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 164 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 3 164 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 164 278 2 1 82 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 164 278 (accept_3_2 1 164 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 164
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 116 163 278 (Eq.refl Bool.true) (allA_of_3_0 116 163 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 117 162 278 (Eq.refl Bool.true) (allA_succ_of_gcd 116 162 278 2 58 81 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 162 278 (accept_3_2 115 162 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 114 162 278 2 57 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 162 278 (Polychromatic418967fa.accept_16_1_2_6_1_2295
  113 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 162 278 2 56 81 139
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 111 162 278
  (Polychromatic418967fa.accept_7_6_1_5_1_322 111 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 110 162 278 2 55 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 109 162 278 (accept_3_2 109 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 162 278 2 54 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 162 278 (Polychromatic418967fa.accept_13_3_6_5_1_2336 107 162 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 162 278 2 53 81 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 162 278
  (Polychromatic418967fa.accept_10_5_2_8_1_135 105 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 162 278 2 52 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 162 278 (accept_3_2 103 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 162 278 2 51 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 162 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 101 162 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 162 278 2 50 81 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 162 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 99 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 162 278 2 49 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 162 278 (accept_3_2 97 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 162 278 2 48 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 162 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 95 162 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 162 278 2 47 81 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 162 278
  (Polychromatic418967fa.accept_11_5_8_3_1_66 93 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 162 278 2 46 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 162 278 (accept_3_2 91 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 162 278 2 45 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 162 278 (Polychromatic418967fa.accept_13_11_6_5_1_2339 89 162 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 162 278 2 44 81 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 162 278
  (Polychromatic418967fa.accept_7_3_1_5_1_44 87 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 162 278 2 43 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 162 278 (accept_3_2 85 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 162 278 2 42 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 162 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 83 162 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 162 278 2 41 81 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 162 278
  (Polychromatic418967fa.accept_7_4_1_5_1_540 81 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 162 278 2 40 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 162 278 (accept_3_2 79 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 162 278 2 39 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 162 278 (Polychromatic418967fa.accept_13_12_6_5_1_2335 77 162 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 162 278 2 38 81 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 162 278
  (Polychromatic418967fa.accept_10_5_2_8_1_135 75 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 162 278 2 37 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 162 278 (accept_3_2 73 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 162 278 2 36 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 162 278 (Polychromatic418967fa.accept_11_5_8_3_1_66 71 162 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 162 278 2 35 81 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 162 278
  (Polychromatic418967fa.accept_7_6_1_5_1_322 69 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 162 278 2 34 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 162 278 (accept_3_2 67 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 162 278 2 33 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 162 278 (Polychromatic418967fa.accept_10_5_2_8_1_135 65 162 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 162 278 2 32 81 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 162 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 63 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 162 278 2 31 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 162 278 (accept_3_2 61 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 162 278 2 30 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 162 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 59 162 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 162 278 2 29 81 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 162 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 57 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 162 278 2 28 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 162 278 (accept_3_2 55 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 162 278 2 27 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 162 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 53 162 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 162 278 2 26 81 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 162 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 51 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 162 278 2 25 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 162 278 (accept_3_2 49 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 162 278 2 24 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 162 278 (Polychromatic418967fa.accept_19_9_10_12_1_6161 47 162 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 162 278 2 23 81 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 162 278
  (Polychromatic418967fa.accept_7_3_1_5_1_44 45 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 162 278 2 22 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 162 278 (accept_3_2 43 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 162 278 2 21 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 162 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 41 162 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 162 278 2 20 81 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 162 278
  (Polychromatic418967fa.accept_7_4_1_5_1_540 39 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 162 278 2 19 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 162 278 (accept_3_2 37 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 162 278 2 18 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 162 278 (Polychromatic418967fa.accept_10_5_2_8_1_135 35 162 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 162 278 2 17 81 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 162 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 33 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 162 278 2 16 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 162 278 (accept_3_2 31 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 162 278 2 15 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 162 278 (Polychromatic418967fa.accept_13_3_6_5_1_2336 29 162 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 162 278 2 14 81 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 162 278
  (Polychromatic418967fa.accept_7_6_1_5_1_322 27 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 162 278 2 13 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 162 278 (accept_3_2 25 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 162 278 2 12 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 162 278 (Polychromatic418967fa.accept_13_10_6_5_1_2297 23 162 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 162 278 2 11 81 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 162 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 21 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 162 278 2 10 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 162 278 (accept_3_2 19 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 162 278 2 9 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 162 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 17 162 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 162 278 2 8 81 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 162 278
  (Polychromatic418967fa.accept_10_5_2_8_1_135 15 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 162 278 2 7 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 162 278 (accept_3_2 13 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 162 278 2 6 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 162 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 11 162 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 162 278 2 5 81 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 162 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 9 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 162 278 2 4 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 162 278 (accept_3_2 7 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 162
  278 2 3 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  162 278 (Polychromatic418967fa.accept_10_5_2_8_1_135 5 162 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 162 278 2 2 81 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 162 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 3 162 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 162 278 2 1 81 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 162 278 (accept_3_2 1 162 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 162
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 118 161 278 (Eq.refl Bool.true) (allA_succ_of_accept 117 161 278
  (Polychromatic418967fa.accept_6_3_5_2_1_12 117 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 116 161 278 (Polychromatic418967fa.accept_12_8_5_2_1_746 116 161 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 161 278 (accept_3_2 115 161 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 114 161 278 (Polychromatic418967fa.accept_11_4_7_3_1_289 114 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 161 278
  (Polychromatic418967fa.accept_10_3_1_8_1_132 113 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 161 278 (accept_3_2 112 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 161 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 111 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 161 278 (Polychromatic418967fa.accept_15_5_11_8_1_1391 110 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 161 278 (accept_3_2 109 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 161 278 (Polychromatic418967fa.accept_15_3_11_8_1_4186 108
  161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 161 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 107 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 161 278 (accept_3_2 106 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 161 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 105 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 161 278 (Polychromatic418967fa.accept_12_8_5_2_1_746 104 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 161 278 (accept_3_2 103 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 161 278 (Polychromatic418967fa.accept_15_12_11_8_1_1392 102
  161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 161 278
  (Polychromatic418967fa.accept_16_5_1_6_1_3367 101 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 161 278 (accept_3_2 100 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 161 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 99 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 161 278 (Polychromatic418967fa.accept_11_10_7_3_1_3679 98 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 161 278 (accept_3_2 97 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 161 278 (Polychromatic418967fa.accept_19_1_9_12_1_6207 96 161
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 161 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 95 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 161 278 (accept_3_2 94 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 161 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 93 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 161 278 (Polychromatic418967fa.accept_11_4_7_3_1_289 92 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 161 278 (accept_3_2 91 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 161 278 (Polychromatic418967fa.accept_19_14_9_12_1_9113 90 161
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 161 278
  (Polychromatic418967fa.accept_10_9_1_8_1_755 89 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 161 278 (accept_3_2 88 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 161 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 87 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 161 278 (Polychromatic418967fa.accept_14_2_7_12_1_1485 86 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 161 278 (accept_3_2 85 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 161 278 (Polychromatic418967fa.accept_22_18_7_14_1_11033 84
  161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 161 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 83 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 161 278 (accept_3_2 82 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 161 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 81 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 161 278 (Polychromatic418967fa.accept_12_8_5_2_1_746 80 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 161 278 (accept_3_2 79 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 161 278 (Polychromatic418967fa.accept_15_3_11_8_1_4186 78 161
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 161 278
  (Polychromatic418967fa.accept_17_9_8_6_1_6050 77 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 161 278 (accept_3_2 76 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 161 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 75 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 161 278 (Polychromatic418967fa.accept_18_2_17_8_1_1893 74 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 161 278 (accept_3_2 73 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 161 278 (Polychromatic418967fa.accept_14_2_7_12_1_1485 72 161
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 161 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 71 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 161 278 (accept_3_2 70 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 161 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 69 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 161 278 (Polychromatic418967fa.accept_12_8_5_2_1_746 68 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 161 278 (accept_3_2 67 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 161 278 (Polychromatic418967fa.accept_16_2_1_6_1_2342 66 161
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 161 278
  (Polychromatic418967fa.accept_11_10_7_3_1_3679 65 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 161 278 (accept_3_2 64 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 161 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 63 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 161 278 (Polychromatic418967fa.accept_19_5_9_12_1_11778 62 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 161 278 (accept_3_2 61 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 161 278 (Polychromatic418967fa.accept_17_9_8_6_1_6050 60 161
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 161 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 59 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 161 278 (accept_3_2 58 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 161 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 161 278 (Polychromatic418967fa.accept_12_8_5_2_1_746 56 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 161 278 (accept_3_2 55 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 161 278 (Polychromatic418967fa.accept_11_10_7_3_1_3679 54 161
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 161 278
  (Polychromatic418967fa.accept_10_3_1_8_1_132 53 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 161 278 (accept_3_2 52 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 161 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 51 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 161 278 (Polychromatic418967fa.accept_15_5_11_8_1_1391 50 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 161 278 (accept_3_2 49 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 161 278 (Polychromatic418967fa.accept_11_4_7_3_1_289 48 161
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 161 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 47 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 161 278 (accept_3_2 46 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 161 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 161 278 (Polychromatic418967fa.accept_12_8_5_2_1_746 44 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 161 278 (accept_3_2 43 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 161 278 (Polychromatic418967fa.accept_15_12_11_8_1_1392 42 161
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 161 278
  (Polychromatic418967fa.accept_18_5_17_8_1_2984 41 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 161 278 (accept_3_2 40 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 161 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 39 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 161 278 (Polychromatic418967fa.accept_18_2_17_8_1_1893 38 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 161 278 (accept_3_2 37 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 161 278 (Polychromatic418967fa.accept_20_16_1_18_1_5617 36 161
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 161 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 35 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 161 278 (accept_3_2 34 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 161 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 161 278 (Polychromatic418967fa.accept_11_10_7_3_1_3679 32 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 161 278 (accept_3_2 31 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 161 278 (Polychromatic418967fa.accept_14_2_7_12_1_1485 30 161
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 161 278
  (Polychromatic418967fa.accept_10_9_1_8_1_755 29 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 161 278 (accept_3_2 28 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 161 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 27 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 161 278 (Polychromatic418967fa.accept_11_4_7_3_1_289 26 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 161 278 (accept_3_2 25 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 161 278 (Polychromatic418967fa.accept_19_5_9_12_1_11778 24 161
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 161 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 23 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 161 278 (accept_3_2 22 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 161 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 161 278 (Polychromatic418967fa.accept_12_8_5_2_1_746 20 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 161 278 (accept_3_2 19 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 161 278 (Polychromatic418967fa.accept_15_3_11_8_1_4186 18 161
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 161 278
  (Polychromatic418967fa.accept_20_17_1_18_1_11536 17 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 161 278 (accept_3_2 16 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 161 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 15 161 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 161 278 (Polychromatic418967fa.accept_17_14_8_6_1_2643 14 161
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 161 278 (accept_3_2 13 161
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 161 278
  (Polychromatic418967fa.accept_15_12_11_8_1_1392 12 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 161 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 11 161 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 161 278 (accept_3_2 10 161 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 161 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 161 278
  (Polychromatic418967fa.accept_12_8_5_2_1_746 8 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 161 278 (accept_3_2 7 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  161 278 (Polychromatic418967fa.accept_24_6_17_14_1_6823 6 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 161 278 (Polychromatic418967fa.accept_14_5_7_12_1_4006 5 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 161 278 (accept_3_2 4 161 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 161 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 3 161 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 161 278
  (Polychromatic418967fa.accept_14_2_7_12_1_1485 2 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 161 278 (accept_3_2 1 161 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 161
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 119 160 278 (Eq.refl Bool.true) (allA_of_3_0 119 160 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 120 159 278 (Eq.refl Bool.true) (allA_succ_of_accept 119 159 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 119 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 159 278 (accept_3_2 118 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 159 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 117 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 159 278 (Polychromatic418967fa.accept_21_11_12_5_1_2224 116 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 159 278 (accept_3_2 115 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 159 278 (Polychromatic418967fa.accept_10_4_9_8_1_125 114 159
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 159 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 113 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 159 278 (accept_3_2 112 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 159 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 111 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 159 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 110 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 159 278 (accept_3_2 109 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 159 278 (Polychromatic418967fa.accept_14_10_5_12_1_3995 108
  159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 159 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 107 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 159 278 (accept_3_2 106 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 159 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 105 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 159 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 104 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 159 278 (accept_3_2 103 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 159 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 102 159
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 159 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 101 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 159 278 (accept_3_2 100 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 159 278 (Polychromatic418967fa.accept_13_8_3_5_1_1636 99 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 159 278 (Polychromatic418967fa.accept_19_3_7_12_1_9105 98 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 159 278 (accept_3_2 97 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 159 278 (Polychromatic418967fa.accept_11_8_5_3_1_694 96 159
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 159 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 95 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 159 278 (accept_3_2 94 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 159 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 93 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 159 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 92 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 159 278 (accept_3_2 91 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 159 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 90 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 159 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 89 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 159 278 (accept_3_2 88 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 159 278 (Polychromatic418967fa.accept_10_7_9_8_1_1135 87 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 159 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 86 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 159 278 (accept_3_2 85 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 159 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 84 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 159 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 83 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 159 278 (accept_3_2 82 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 159 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 81 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 159 278 (Polychromatic418967fa.accept_13_2_3_5_1_2294 80 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 159 278 (accept_3_2 79 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 159 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 78 159
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 159 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 77 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 159 278 (accept_3_2 76 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 159 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 75 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 159 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 74 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 159 278 (accept_3_2 73 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 159 278 (Polychromatic418967fa.accept_19_15_7_12_1_11763 72 159 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 159 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 71 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 159 278 (accept_3_2 70 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 159 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 69 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 159 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 68 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 159 278 (accept_3_2 67 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 159 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 66 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 159 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 65 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 159 278 (accept_3_2 64 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 159 278 (Polychromatic418967fa.accept_11_8_5_3_1_694 63 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 159 278 (Polychromatic418967fa.accept_15_2_9_8_1_736 62 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 159 278 (accept_3_2 61 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 159 278 (Polychromatic418967fa.accept_13_8_3_5_1_1636 60 159
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 159 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 59 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 159 278 (accept_3_2 58 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 159 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 57 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 159 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 56 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 159 278 (accept_3_2 55 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 159 278 (Polychromatic418967fa.accept_10_4_9_8_1_125 54 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 159 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 53 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 159 278 (accept_3_2 52 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 159 278 (Polychromatic418967fa.accept_10_1_9_8_1_123 51 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 159 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 50 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 159 278 (accept_3_2 49 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 159 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 48 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 159 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 47 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 159 278 (accept_3_2 46 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 159 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 45 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 159 278 (Polychromatic418967fa.accept_10_4_9_8_1_125 44 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 159 278 (accept_3_2 43 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 159 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 42 159
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 159 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 41 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 159 278 (accept_3_2 40 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 159 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 39 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 159 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 38 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 159 278 (accept_3_2 37 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 159 278 (Polychromatic418967fa.accept_21_15_12_5_1_9766 36 159 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 159 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 35 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 159 278 (accept_3_2 34 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 159 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 33 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 159 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 32 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 159 278 (accept_3_2 31 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 159 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 30 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 159 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 29 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 159 278 (accept_3_2 28 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 159 278 (Polychromatic418967fa.accept_10_7_9_8_1_1135 27 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 159 278 (Polychromatic418967fa.accept_25_1_9_3_1_8289 26 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 159 278 (accept_3_2 25 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 159 278 (Polychromatic418967fa.accept_10_4_9_8_1_125 24 159
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 159 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 23 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 159 278 (accept_3_2 22 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 159 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 21 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 159 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 20 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 159 278 (accept_3_2 19 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 159 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 18 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 159 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 17 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 159 278 (accept_3_2 16 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 159 278 (Polychromatic418967fa.accept_13_2_3_5_1_2294 15 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 159 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 14 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 159 278 (accept_3_2 13 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 159 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 12 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 159 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 11 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 159 278 (accept_3_2 10 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  159 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 9 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 159 278 (Polychromatic418967fa.accept_11_8_5_3_1_694 8 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 159 278 (accept_3_2 7 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 159 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 6 159 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 159 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 5 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 159 278 (accept_3_2 4 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  159 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 3 159 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 159 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 2 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 159 278 (accept_3_2 1 159 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 159
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 121 158 278 (Eq.refl Bool.true) (allA_succ_of_gcd 120 158 278 2 60 79 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 119 158 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 119 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 118 158 278 2 59 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 117 158 278 (Polychromatic418967fa.accept_11_7_4_3_1_302 117 158 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 116 158 278 2 58 79 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 158 278 (accept_3_2 115 158 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 114 158 278 2 57 79 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 158 278
  (Polychromatic418967fa.accept_7_1_4_5_1_35 113 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 158 278 2 56 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 158 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 111 158 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 158 278 2 55 79 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 158 278 (accept_3_2 109 158 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 158 278 2 54 79 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 158 278
  (Polychromatic418967fa.accept_7_2_4_5_1_313 107 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 158 278 2 53 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 105 158 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 105 158 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 158 278 2 52 79 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 158 278 (accept_3_2 103 158 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 158 278 2 51 79 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 158 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 101 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 158 278 2 50 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 158 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 99 158 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 158 278 2 49 79 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 158 278 (accept_3_2 97 158 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 158 278 2 48 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 158 278 (Polychromatic418967fa.accept_11_7_4_3_1_302
  95 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 158 278 2 47 79 139
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 158 278
  (Polychromatic418967fa.accept_7_2_4_5_1_313 93 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 158 278 2 46 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 158 278 (accept_3_2 91 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 158 278 2 45 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 158 278 (Polychromatic418967fa.accept_17_4_5_6_1_8717 89 158 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 158 278 2 44 79 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 158 278
  (Polychromatic418967fa.accept_9_6_5_8_1_598 87 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 158 278 2 43 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 158 278 (accept_3_2 85 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 158 278 2 42 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 158 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 83 158 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 158 278 2 41 79 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 158 278
  (Polychromatic418967fa.accept_13_3_2_5_1_1632 81 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 158 278 2 40 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 158 278 (accept_3_2 79 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 158 278 2 39 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 158 278 (Polychromatic418967fa.accept_13_12_2_5_1_1634 77 158 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 158 278 2 38 79 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 158 278
  (Polychromatic418967fa.accept_9_3_5_8_1_99 75 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 158 278 2 37 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 158 278 (accept_3_2 73 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 158 278 2 36 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 158 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 71 158 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 158 278 2 35 79 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 158 278
  (Polychromatic418967fa.accept_7_6_4_5_1_314 69 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 158 278 2 34 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 158 278 (accept_3_2 67 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 158 278 2 33 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 158 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 65 158 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 158 278 2 32 79 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 158 278
  (Polychromatic418967fa.accept_23_17_20_2_1_12264 63 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 62 158 278 2 31 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 61 158 278 (accept_3_2 61 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 158 278 2 30 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 158 278 (Polychromatic418967fa.accept_13_7_2_5_1_2344 59 158 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 158 278 2 29 79 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 158 278
  (Polychromatic418967fa.accept_7_1_4_5_1_35 57 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 158 278 2 28 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 158 278 (accept_3_2 55 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 158 278 2 27 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 158 278 (Polychromatic418967fa.accept_19_15_6_12_1_7746 53 158 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 158 278 2 26 79 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 158 278
  (Polychromatic418967fa.accept_7_2_4_5_1_313 51 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 158 278 2 25 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 158 278 (accept_3_2 49 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 158 278 2 24 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 158 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 47 158 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 158 278 2 23 79 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 158 278
  (Polychromatic418967fa.accept_17_11_5_6_1_4928 45 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 158 278 2 22 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 158 278 (accept_3_2 43 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 158 278 2 21 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 158 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 41 158 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 158 278 2 20 79 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 158 278
  (Polychromatic418967fa.accept_9_3_5_8_1_99 39 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 158 278 2 19 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 158 278 (accept_3_2 37 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 158 278 2 18 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 158 278 (Polychromatic418967fa.accept_13_9_2_5_1_2310 35 158 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 158 278 2 17 79 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 158 278
  (Polychromatic418967fa.accept_9_6_5_8_1_598 33 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 158 278 2 16 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 158 278 (accept_3_2 31 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 158 278 2 15 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 158 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 29 158 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 158 278 2 14 79 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 158 278
  (Polychromatic418967fa.accept_7_6_4_5_1_314 27 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 158 278 2 13 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 158 278 (accept_3_2 25 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 158 278 2 12 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 158 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 23 158 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 158 278 2 11 79 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 158 278
  (Polychromatic418967fa.accept_9_3_5_8_1_99 21 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 158 278 2 10 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 158 278 (accept_3_2 19 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 158 278 2 9 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 158 278 (Polychromatic418967fa.accept_13_4_2_5_1_4045 17 158 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 158 278 2 8 79 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 158 278
  (Polychromatic418967fa.accept_7_1_4_5_1_35 15 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 158 278 2 7 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 158 278 (accept_3_2 13 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 158 278 2 6 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 158 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 11 158 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 158 278 2 5 79 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 158 278
  (Polychromatic418967fa.accept_7_2_4_5_1_313 9 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 158 278 2 4 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 158 278 (accept_3_2 7 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 158
  278 2 3 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  158 278 (Polychromatic418967fa.accept_18_5_14_8_1_2966 5 158 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 158 278 2 2 79 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 158 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 3 158 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 158 278 2 1 79 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 158 278 (accept_3_2 1 158 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 158
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 122 157 278 (Eq.refl Bool.true) (allA_of_3_0 122 157 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 123 156 278 (Eq.refl Bool.true) (allA_succ_of_gcd 122 156 278 2 61 78 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 121 156 278 (accept_3_2 121 156 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 120 156 278 2 60 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 119 156 278 (Polychromatic418967fa.accept_9_2_3_8_1_318
  119 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 118 156 278 2 59 78 139
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 117 156 278
  (Polychromatic418967fa.accept_21_12_9_5_1_6547 117 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 116 156 278 2 58 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 115 156 278 (accept_3_2 115 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 156 278 2 57 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 156 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 113 156 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 156 278 2 56 78 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 111 156 278
  (Polychromatic418967fa.accept_11_1_2_3_1_688 111 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 110 156 278 2 55 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 109 156 278 (accept_3_2 109 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 156 278 2 54 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 156 278 (Polychromatic418967fa.accept_15_2_6_8_1_754 107 156 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 156 278 2 53 78 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 156 278
  (Polychromatic418967fa.accept_9_6_3_8_1_595 105 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 156 278 2 52 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 156 278 (accept_3_2 103 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 156 278 2 51 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 156 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 101 156 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 156 278 2 50 78 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 156 278
  (Polychromatic418967fa.accept_17_14_3_6_1_3716 99 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 156 278 2 49 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 156 278 (accept_3_2 97 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 156 278 2 48 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 156 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 95 156 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 156 278 2 47 78 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 156 278
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 93 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 156 278 2 46 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 156 278 (accept_3_2 91 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 156 278 2 45 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 156 278 (Polychromatic418967fa.accept_11_1_2_3_1_688 89 156 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 156 278 2 44 78 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 156 278
  (Polychromatic418967fa.accept_7_3_2_5_1_147 87 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 156 278 2 43 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 156 278 (accept_3_2 85 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 156 278 2 42 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 156 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 83 156 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 156 278 2 41 78 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 156 278
  (Polychromatic418967fa.accept_7_4_2_5_1_527 81 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 156 278 2 40 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 156 278 (accept_3_2 79 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 156 278 2 39 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 156 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 77 156 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 156 278 2 38 78 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 156 278
  (Polychromatic418967fa.accept_18_3_12_8_1_5415 75 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 156 278 2 37 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 156 278 (accept_3_2 73 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 156 278 2 36 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 156 278 (Polychromatic418967fa.accept_20_11_16_18_1_2885 71 156 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 156 278 2 35 78 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 156 278
  (Polychromatic418967fa.accept_9_6_3_8_1_595 69 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 156 278 2 34 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 156 278 (accept_3_2 67 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 156 278 2 33 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 156 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 65 156 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 156 278 2 32 78 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 156 278
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 63 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 156 278 2 31 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 156 278 (accept_3_2 61 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 156 278 2 30 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 156 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 59 156 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 156 278 2 29 78 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 156 278
  (Polychromatic418967fa.accept_18_3_12_8_1_5415 57 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 156 278 2 28 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 156 278 (accept_3_2 55 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 156 278 2 27 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 156 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 53 156 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 156 278 2 26 78 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 156 278
  (Polychromatic418967fa.accept_9_6_3_8_1_595 51 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 156 278 2 25 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 156 278 (accept_3_2 49 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 156 278 2 24 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 156 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 47 156 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 156 278 2 23 78 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 156 278
  (Polychromatic418967fa.accept_7_3_2_5_1_147 45 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 156 278 2 22 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 156 278 (accept_3_2 43 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 156 278 2 21 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 156 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 41 156 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 156 278 2 20 78 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 156 278
  (Polychromatic418967fa.accept_7_4_2_5_1_527 39 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 156 278 2 19 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 156 278 (accept_3_2 37 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 156 278 2 18 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 156 278 (Polychromatic418967fa.accept_14_7_2_12_1_1430 35 156 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 156 278 2 17 78 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 156 278
  (Polychromatic418967fa.accept_9_6_3_8_1_595 33 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 156 278 2 16 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 156 278 (accept_3_2 31 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 156 278 2 15 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 156 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 29 156 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 156 278 2 14 78 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 156 278
  (Polychromatic418967fa.accept_19_8_4_12_1_4768 27 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 156 278 2 13 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 156 278 (accept_3_2 25 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 156 278 2 12 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 156 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 23 156 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 156 278 2 11 78 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 156 278
  (Polychromatic418967fa.accept_14_7_2_12_1_1430 21 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 156 278 2 10 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 156 278 (accept_3_2 19 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 156 278 2 9 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 156 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 17 156 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 156 278 2 8 78 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 156 278
  (Polychromatic418967fa.accept_9_6_3_8_1_595 15 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 156 278 2 7 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 156 278 (accept_3_2 13 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 156 278 2 6 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 156 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 11 156 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 156 278 2 5 78 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 156 278
  (Polychromatic418967fa.accept_17_9_3_6_1_11232 9 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 156 278 2 4 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 156 278 (accept_3_2 7 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 156
  278 2 3 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  156 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 5 156 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 156 278 2 2 78 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 156 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 3 156 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 156 278 2 1 78 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 156 278 (accept_3_2 1 156 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 156
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 124 155 278 (Eq.refl Bool.true) (allA_succ_of_accept 123 155 278
  (Polychromatic418967fa.accept_6_3_5_2_1_12 123 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 122 155 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 122 155 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 155 278 (accept_3_2 121 155 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 120 155 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 120 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 155 278
  (Polychromatic418967fa.accept_13_2_12_5_1_1602 119 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 118 155 278 (accept_3_2 118 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 117 155 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 117 155 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 155 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 116 155
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 155 278 (accept_3_2 115 155
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 155 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 114 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 155 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 113 155 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 155 278 (accept_3_2 112 155 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 155 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 111 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 155 278
  (Polychromatic418967fa.accept_13_6_12_5_1_2304 110 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 155 278 (accept_3_2 109 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 108 155 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 108 155 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 155 278 (Polychromatic418967fa.accept_10_7_5_8_1_1167 107 155
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 155 278 (accept_3_2 106 155
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 155 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 105 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 155 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 104 155 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 155 278 (accept_3_2 103 155 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 155 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 102 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 155 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 101 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 155 278 (accept_3_2 100 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 155 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 99 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 155 278 (Polychromatic418967fa.accept_13_7_12_5_1_1603 98 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 155 278 (accept_3_2 97 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 155 278 (Polychromatic418967fa.accept_9_6_2_8_1_592 96 155 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 155 278
  (Polychromatic418967fa.accept_7_4_1_5_1_540 95 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 155 278 (accept_3_2 94 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 155 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 93 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 155 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 92 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 155 278 (accept_3_2 91 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 155 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 90 155 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 155 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 89 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 155 278 (accept_3_2 88 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 155 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 87 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 155 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 86 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 155 278 (accept_3_2 85 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 155 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 84 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 155 278
  (Polychromatic418967fa.accept_7_6_1_5_1_322 83 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 155 278 (accept_3_2 82 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 155 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 81 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 155 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 80 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 155 278 (accept_3_2 79 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 155 278 (Polychromatic418967fa.accept_9_6_2_8_1_592 78 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 155 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 77 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 155 278 (accept_3_2 76 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 155 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 75 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 155 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 74 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 155 278 (accept_3_2 73 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 155 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 72 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 155 278
  (Polychromatic418967fa.accept_13_6_12_5_1_2304 71 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 155 278 (accept_3_2 70 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 155 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 69 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 155 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 68 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 155 278 (accept_3_2 67 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 155 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 66 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 155 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 65 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 155 278 (accept_3_2 64 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 155 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 155 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 62 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 155 278 (accept_3_2 61 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 155 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 60 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 155 278
  (Polychromatic418967fa.accept_7_3_1_5_1_44 59 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 155 278 (accept_3_2 58 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 155 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 57 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 155 278 (Polychromatic418967fa.accept_12_8_11_2_1_1277 56 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 155 278 (accept_3_2 55 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 155 278 (Polychromatic418967fa.accept_13_2_12_5_1_1602 54 155
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 155 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 53 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 155 278 (accept_3_2 52 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 155 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 51 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 155 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 50 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 155 278 (accept_3_2 49 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 155 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 48 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 155 278
  (Polychromatic418967fa.accept_10_7_5_8_1_1167 47 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 155 278 (accept_3_2 46 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 155 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 45 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 155 278 (Polychromatic418967fa.accept_12_8_11_2_1_1277 44 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 155 278 (accept_3_2 43 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 155 278 (Polychromatic418967fa.accept_9_6_2_8_1_592 42 155 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 155 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 41 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 155 278 (accept_3_2 40 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 155 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 155 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 38 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 155 278 (accept_3_2 37 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 155 278 (Polychromatic418967fa.accept_16_4_11_6_1_5591 36 155 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 155 278
  (Polychromatic418967fa.accept_11_2_1_3_1_683 35 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 155 278 (accept_3_2 34 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 155 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 33 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 155 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 32 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 155 278 (accept_3_2 31 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 155 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 30 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 155 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 29 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 155 278 (accept_3_2 28 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 155 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 155 278 (Polychromatic418967fa.accept_15_11_5_8_1_3157 26 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 155 278 (accept_3_2 25 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 155 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 24 155 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 155 278
  (Polychromatic418967fa.accept_9_5_2_8_1_109 23 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 155 278 (accept_3_2 22 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 155 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 21 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 155 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 20 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 155 278 (accept_3_2 19 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 155 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 18 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 155 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 17 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 155 278 (accept_3_2 16 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 155 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 155 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 14 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 155 278 (accept_3_2 13 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 155 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 12 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 155 278
  (Polychromatic418967fa.accept_7_4_1_5_1_540 11 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 155 278 (accept_3_2 10 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  155 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 9 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 155 278 (Polychromatic418967fa.accept_12_8_11_2_1_1277 8 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 155 278 (accept_3_2 7 155 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 155 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 6 155 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 155 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 5 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 155 278 (accept_3_2 4 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  155 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 155 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 155 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 2 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 155 278 (accept_3_2 1 155 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 155
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 125 154 278 (Eq.refl Bool.true) (allA_of_3_0 125 154 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 126 153 278 (Eq.refl Bool.true) (allA_succ_of_accept 125 153 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 125 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 153 278 (accept_3_2 124 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 153 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 123 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 153 278 (Polychromatic418967fa.accept_19_8_1_12_1_4804 122 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 153 278 (accept_3_2 121 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 153 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 120 153
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 153 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 119 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 153 278 (accept_3_2 118 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 153 278 (Polychromatic418967fa.accept_11_7_10_3_1_633 117 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 153 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 116 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 153 278 (accept_3_2 115 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 153 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 114 153
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 153 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 113 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 153 278 (accept_3_2 112 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 153 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 111 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 153 278 (Polychromatic418967fa.accept_13_6_10_5_1_1648 110 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 153 278 (accept_3_2 109 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 153 278 (Polychromatic418967fa.accept_13_4_10_5_1_1644 108
  153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 153 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 107 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 153 278 (accept_3_2 106 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 153 278 (Polychromatic418967fa.accept_10_5_3_8_1_1165 105 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 153 278 (Polychromatic418967fa.accept_14_6_13_12_1_810 104 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 153 278 (accept_3_2 103 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 153 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 102 153
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 153 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 101 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 153 278 (accept_3_2 100 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 153 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 99 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 153 278 (Polychromatic418967fa.accept_16_2_9_6_1_4441 98 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 153 278 (accept_3_2 97 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 153 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 96 153
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 153 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 95 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 153 278 (accept_3_2 94 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 153 278 (Polychromatic418967fa.accept_13_2_10_5_1_1643 93 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 153 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 92 153 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 153 278 (accept_3_2 91 153 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 153 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 90 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 153 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 89 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 153 278 (accept_3_2 88 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 153 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 87 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 153 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 86 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 153 278 (accept_3_2 85 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 153 278 (Polychromatic418967fa.accept_11_7_10_3_1_633 84 153
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 153 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 83 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 153 278 (accept_3_2 82 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 153 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 81 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 153 278 (Polychromatic418967fa.accept_13_2_10_5_1_1643 80 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 153 278 (accept_3_2 79 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 153 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 78 153 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 153 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 77 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 153 278 (accept_3_2 76 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 153 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 75 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 153 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 74 153 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 153 278 (accept_3_2 73 153 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 153 278 (Polychromatic418967fa.accept_15_12_3_8_1_5245 72 153 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 153 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 71 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 153 278 (accept_3_2 70 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 153 278 (Polychromatic418967fa.accept_13_4_10_5_1_1644 69 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 153 278 (Polychromatic418967fa.accept_19_11_1_12_1_6237 68 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 153 278 (accept_3_2 67 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 153 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 66 153
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 153 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 65 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 153 278 (accept_3_2 64 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 153 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 63 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 153 278 (Polychromatic418967fa.accept_11_7_10_3_1_633 62 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 153 278 (accept_3_2 61 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 153 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 60 153 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 153 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 59 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 153 278 (accept_3_2 58 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 153 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 57 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 153 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 56 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 153 278 (accept_3_2 55 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 153 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 54 153
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 153 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 53 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 153 278 (accept_3_2 52 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 153 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 51 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 153 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 50 153 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 153 278 (accept_3_2 49 153 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 153 278 (Polychromatic418967fa.accept_14_6_13_12_1_810 48 153 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 153 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 47 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 153 278 (accept_3_2 46 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 153 278 (Polychromatic418967fa.accept_10_5_3_8_1_1165 45 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 153 278 (Polychromatic418967fa.accept_27_17_18_8_1_17063 44 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 153 278 (accept_3_2 43 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 153 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 42 153
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 153 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 41 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 153 278 (accept_3_2 40 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 153 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 39 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 153 278 (Polychromatic418967fa.accept_27_11_18_8_1_15152 38 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 153 278 (accept_3_2 37 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 153 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 36 153 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 153 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 35 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 153 278 (accept_3_2 34 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 153 278 (Polychromatic418967fa.accept_21_12_6_5_1_3484 33 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 153 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 32 153 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 153 278 (accept_3_2 31 153 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 153 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 30 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 153 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 29 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 153 278 (accept_3_2 28 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 153 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 27 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 153 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 26 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 153 278 (accept_3_2 25 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 153 278 (Polychromatic418967fa.accept_15_9_3_8_1_3155 24 153
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 153 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 23 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 153 278 (accept_3_2 22 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 153 278 (Polychromatic418967fa.accept_10_1_3_8_1_136 21 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 153 278 (Polychromatic418967fa.accept_14_6_13_12_1_810 20 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 153 278 (accept_3_2 19 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 153 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 18 153 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 153 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 17 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 153 278 (accept_3_2 16 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 153 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 15 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 153 278 (Polychromatic418967fa.accept_27_14_18_8_1_17062 14 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 153 278 (accept_3_2 13 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 153 278 (Polychromatic418967fa.accept_15_12_3_8_1_5245 12 153
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 153 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 11 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 153 278 (accept_3_2 10 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  153 278 (Polychromatic418967fa.accept_15_9_3_8_1_3155 9 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 153 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 8 153 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 153 278 (accept_3_2 7 153 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 153 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 6 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 153 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 5 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 153 278 (accept_3_2 4 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  153 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 3 153 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 153 278 (Polychromatic418967fa.accept_13_2_10_5_1_1643 2 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 153 278 (accept_3_2 1 153 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 153
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 127 152 278 (Eq.refl Bool.true) (allA_succ_of_gcd 126 152 278 2 63 76 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 125 152 278
  (Polychromatic418967fa.accept_10_5_2_8_1_135 125 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 124 152 278 2 62 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 123 152 278 (Polychromatic418967fa.accept_25_23_2_3_1_17061 123 152 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 122 152 278 2 61 76 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 121 152 278 (accept_3_2 121 152 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 120 152 278 2 60 76 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 119 152 278
  (Polychromatic418967fa.accept_12_11_8_2_1_1274 119 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 118 152 278 2 59 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 117 152 278 (Polychromatic418967fa.accept_22_7_20_14_1_14040 117 152 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 116 152 278 2 58 76 139 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 152 278 (accept_3_2
  115 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 114 152 278 2 57 76 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 152 278
  (Polychromatic418967fa.accept_12_5_8_2_1_309 113 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 152 278 2 56 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 152 278 (Polychromatic418967fa.accept_15_6_2_8_1_2223 111 152 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 152 278 2 55 76 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 152 278 (accept_3_2 109 152 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 152 278 2 54 76 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 152 278
  (Polychromatic418967fa.accept_12_11_8_2_1_1274 107 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 106 152 278 2 53 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 105 152 278 (Polychromatic418967fa.accept_10_5_2_8_1_135 105 152 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 152 278 2 52 76 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 152 278 (accept_3_2 103 152 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 152 278 2 51 76 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 152 278
  (Polychromatic418967fa.accept_12_5_8_2_1_309 101 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 152 278 2 50 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 152 278 (Polychromatic418967fa.accept_15_9_2_8_1_1379 99 152 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 152 278 2 49 76 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 152 278 (accept_3_2 97 152 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 152 278 2 48 76 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 152 278
  (Polychromatic418967fa.accept_10_5_2_8_1_135 95 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 152 278 2 47 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 152 278 (Polychromatic418967fa.accept_13_2_9_5_1_959 93 152 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 152 278 2 46 76 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 152 278 (accept_3_2 91 152 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 152 278 2 45 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 152 278 (Polychromatic418967fa.accept_12_5_8_2_1_309
  89 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 152 278 2 44 76 139
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 152 278
  (Polychromatic418967fa.accept_26_9_22_18_1_17060 87 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 86 152 278 2 43 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 85 152 278 (accept_3_2 85 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 152 278 2 42 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 152 278 (Polychromatic418967fa.accept_11_6_9_3_1_1103 83 152 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 152 278 2 41 76 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 152 278
  (Polychromatic418967fa.accept_13_3_9_5_1_2340 81 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 152 278 2 40 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 152 278 (accept_3_2 79 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 152 278 2 39 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 152 278 (Polychromatic418967fa.accept_12_5_8_2_1_309 77 152 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 152 278 2 38 76 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 152 278
  (Polychromatic418967fa.accept_10_5_2_8_1_135 75 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 152 278 2 37 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 152 278 (accept_3_2 73 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 152 278 2 36 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 152 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 71 152 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 152 278 2 35 76 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 152 278
  (Polychromatic418967fa.accept_13_4_9_5_1_1641 69 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 152 278 2 34 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 152 278 (accept_3_2 67 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 152 278 2 33 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 152 278 (Polychromatic418967fa.accept_10_5_2_8_1_135 65 152 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 152 278 2 32 76 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 152 278
  (Polychromatic418967fa.accept_27_9_17_8_1_5440 63 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 152 278 2 31 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 152 278 (accept_3_2 61 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 152 278 2 30 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 152 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 59 152 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 152 278 2 29 76 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 152 278
  (Polychromatic418967fa.accept_23_11_14_2_1_13877 57 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 56 152 278 2 28 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 55 152 278 (accept_3_2 55 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 152 278 2 27 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 152 278 (Polychromatic418967fa.accept_12_5_8_2_1_309 53 152 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 152 278 2 26 76 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 152 278
  (Polychromatic418967fa.accept_15_6_2_8_1_2223 51 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 152 278 2 25 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 152 278 (accept_3_2 49 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 152 278 2 24 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 152 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 47 152 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 152 278 2 23 76 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 152 278
  (Polychromatic418967fa.accept_10_5_2_8_1_135 45 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 152 278 2 22 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 152 278 (accept_3_2 43 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 152 278 2 21 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 152 278 (Polychromatic418967fa.accept_12_5_8_2_1_309 41 152 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 152 278 2 20 76 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 152 278
  (Polychromatic418967fa.accept_11_6_9_3_1_1103 39 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 152 278 2 19 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 152 278 (accept_3_2 37 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 152 278 2 18 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 152 278 (Polychromatic418967fa.accept_10_5_2_8_1_135 35 152 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 152 278 2 17 76 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 152 278
  (Polychromatic418967fa.accept_22_11_20_14_1_12551 33 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 32 152 278 2 16 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 31 152 278 (accept_3_2 31 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 152 278 2 15 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 152 278 (Polychromatic418967fa.accept_12_5_8_2_1_309 29 152 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 152 278 2 14 76 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 152 278
  (Polychromatic418967fa.accept_13_1_9_5_1_1598 27 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 152 278 2 13 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 152 278 (accept_3_2 25 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 152 278 2 12 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 152 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 23 152 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 152 278 2 11 76 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 152 278
  (Polychromatic418967fa.accept_15_6_2_8_1_2223 21 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 152 278 2 10 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 152 278 (accept_3_2 19 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 152 278 2 9 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 152 278 (Polychromatic418967fa.accept_11_6_9_3_1_1103 17 152 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 152 278 2 8 76 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 152 278
  (Polychromatic418967fa.accept_10_5_2_8_1_135 15 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 152 278 2 7 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 152 278 (accept_3_2 13 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 152 278 2 6 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 152 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 11 152 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 152 278 2 5 76 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 152 278
  (Polychromatic418967fa.accept_15_9_2_8_1_1379 9 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 152 278 2 4 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 152 278 (accept_3_2 7 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 152
  278 2 3 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  152 278 (Polychromatic418967fa.accept_10_5_2_8_1_135 5 152 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 152 278 2 2 76 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 152 278 (Polychromatic418967fa.accept_13_3_9_5_1_2340 3 152 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 152 278 2 1 76 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 152 278 (accept_3_2 1 152 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 152
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 128 151 278 (Eq.refl Bool.true) (allA_of_3_0 128 151 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 129 150 278 (Eq.refl Bool.true) (allA_succ_of_gcd 128 150 278 2 64 75 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 127 150 278 (accept_3_2 127 150 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 126 150 278 2 63 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 125 150 278 (Polychromatic418967fa.accept_11_4_7_3_1_289
  125 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 124 150 278 2 62 75 139
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 123 150 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 123 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 122 150 278 2 61 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 121 150 278 (accept_3_2 121 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 120 150 278 2 60 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 119 150 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 119 150 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 118 150 278 2 59 75 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 117 150 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 117 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 116 150 278 2 58 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 115 150 278 (accept_3_2 115 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 150 278 2 57 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 150 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 113 150 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 150 278 2 56 75 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 111 150 278
  (Polychromatic418967fa.accept_9_3_6_8_1_308 111 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 110 150 278 2 55 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 109 150 278 (accept_3_2 109 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 150 278 2 54 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 150 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 107 150 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 150 278 2 53 75 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 150 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 105 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 150 278 2 52 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 150 278 (accept_3_2 103 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 150 278 2 51 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 150 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 101 150 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 150 278 2 50 75 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 150 278
  (Polychromatic418967fa.accept_7_1_3_5_1_33 99 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 150 278 2 49 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 150 278 (accept_3_2 97 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 150 278 2 48 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 150 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 95 150 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 150 278 2 47 75 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 150 278
  (Polychromatic418967fa.accept_7_2_3_5_1_34 93 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 150 278 2 46 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 150 278 (accept_3_2 91 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 150 278 2 45 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 150 278 (Polychromatic418967fa.accept_13_11_7_5_1_2314 89 150 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 150 278 2 44 75 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 150 278
  (Polychromatic418967fa.accept_11_10_7_3_1_3679 87 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 150 278 2 43 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 150 278 (accept_3_2 85 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 150 278 2 42 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 150 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 83 150 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 150 278 2 41 75 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 150 278
  (Polychromatic418967fa.accept_11_4_7_3_1_289 81 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 150 278 2 40 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 150 278 (accept_3_2 79 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 150 278 2 39 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 150 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 77 150 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 150 278 2 38 75 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 150 278
  (Polychromatic418967fa.accept_9_3_6_8_1_308 75 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 150 278 2 37 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 150 278 (accept_3_2 73 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 150 278 2 36 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 150 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 71 150 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 150 278 2 35 75 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 150 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 69 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 150 278 2 34 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 150 278 (accept_3_2 67 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 150 278 2 33 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 150 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 65 150 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 150 278 2 32 75 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 150 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 63 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 150 278 2 31 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 150 278 (accept_3_2 61 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 150 278 2 30 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 150 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 59 150 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 150 278 2 29 75 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 150 278
  (Polychromatic418967fa.accept_7_1_3_5_1_33 57 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 150 278 2 28 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 150 278 (accept_3_2 55 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 150 278 2 27 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 150 278 (Polychromatic418967fa.accept_19_15_17_12_1_7723 53 150 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 150 278 2 26 75 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 150 278
  (Polychromatic418967fa.accept_7_2_3_5_1_34 51 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 150 278 2 25 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 150 278 (accept_3_2 49 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 150 278 2 24 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 150 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 47 150 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 150 278 2 23 75 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 150 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 45 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 150 278 2 22 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 150 278 (accept_3_2 43 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 150 278 2 21 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 150 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 41 150 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 150 278 2 20 75 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 150 278
  (Polychromatic418967fa.accept_9_3_6_8_1_308 39 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 150 278 2 19 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 150 278 (accept_3_2 37 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 150 278 2 18 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 150 278 (Polychromatic418967fa.accept_20_15_10_18_1_8658 35 150 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 150 278 2 17 75 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 150 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 33 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 150 278 2 16 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 150 278 (accept_3_2 31 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 150 278 2 15 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 150 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 29 150 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 150 278 2 14 75 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 150 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 27 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 150 278 2 13 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 150 278 (accept_3_2 25 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 150 278 2 12 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 150 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 23 150 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 150 278 2 11 75 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 150 278
  (Polychromatic418967fa.accept_9_3_6_8_1_308 21 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 150 278 2 10 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 150 278 (accept_3_2 19 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 150 278 2 9 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 150 278 (Polychromatic418967fa.accept_20_17_10_18_1_4150 17 150 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 150 278 2 8 75 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 150 278
  (Polychromatic418967fa.accept_7_1_3_5_1_33 15 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 150 278 2 7 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 150 278 (accept_3_2 13 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 150 278 2 6 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 150 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 11 150 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 150 278 2 5 75 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 150 278
  (Polychromatic418967fa.accept_7_2_3_5_1_34 9 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 150 278 2 4 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 150 278 (accept_3_2 7 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 150
  278 2 3 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  150 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 5 150 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 150 278 2 2 75 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 150 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 3 150 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 150 278 2 1 75 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 150 278 (accept_3_2 1 150 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 150
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 130 149 278 (Eq.refl Bool.true) (allA_succ_of_accept 129 149 278
  (Polychromatic418967fa.accept_6_3_5_2_1_12 129 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 128 149 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 128 149 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 149 278 (accept_3_2 127 149 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 126 149 278 (Polychromatic418967fa.accept_15_6_14_8_1_245 126 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 149 278
  (Polychromatic418967fa.accept_15_5_14_8_1_1376 125 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 124 149 278 (accept_3_2 124 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 123 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 123 149 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 149 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 122 149
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 149 278 (accept_3_2 121 149
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 149 278
  (Polychromatic418967fa.accept_9_3_5_8_1_99 120 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 119 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 119 149 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 149 278 (accept_3_2 118 149 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 117 149 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 117 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 149 278
  (Polychromatic418967fa.accept_7_4_2_5_1_527 116 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 149 278 (accept_3_2 115 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 149 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 114 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 149 278 (Polychromatic418967fa.accept_16_1_5_6_1_4435 113 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 149 278 (accept_3_2 112 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 111 149
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 149 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 110 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 149 278 (accept_3_2 109 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 149 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 108 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 107 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 149 278 (accept_3_2 106 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 149 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 105 149
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 149 278
  (Polychromatic418967fa.accept_10_4_9_8_1_125 104 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 149 278 (accept_3_2 103 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 149 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 102 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 149 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 101 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 149 278 (accept_3_2 100 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 99 149 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 149 278
  (Polychromatic418967fa.accept_27_17_14_8_1_17059 98 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 97 149 278 (accept_3_2 97 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 96 149 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 96 149 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 95 149 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 149 278 (accept_3_2 94 149 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 149 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 93
  149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 149 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 92 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 149 278 (accept_3_2 91 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 149 278 (Polychromatic418967fa.accept_13_12_6_5_1_2335 90 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 149 278 (Polychromatic418967fa.accept_13_11_6_5_1_2339 89 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 149 278 (accept_3_2 88 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 87 149 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 149 278
  (Polychromatic418967fa.accept_11_9_6_3_1_1668 86 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 149 278 (accept_3_2 85 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 149 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 84 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 83 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 149 278 (accept_3_2 82 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 149 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 81 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 149 278
  (Polychromatic418967fa.accept_7_3_2_5_1_147 80 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 149 278 (accept_3_2 79 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 149 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 78 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 149 278 (Polychromatic418967fa.accept_10_7_9_8_1_1135 77 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 149 278 (accept_3_2 76 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 75 149 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 149 278
  (Polychromatic418967fa.accept_7_4_2_5_1_527 74 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 149 278 (accept_3_2 73 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 149 278 (Polychromatic418967fa.accept_19_15_16_12_1_4779 72 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 71 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 71 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 149 278 (accept_3_2 70 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 149 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 69 149 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 149 278
  (Polychromatic418967fa.accept_12_8_5_2_1_746 68 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 149 278 (accept_3_2 67 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 149 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 66 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 149 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 65 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 149 278 (accept_3_2 64 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 63 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 149 278
  (Polychromatic418967fa.accept_13_10_6_5_1_2297 62 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 149 278 (accept_3_2 61 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 149 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 60 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 59 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 149 278 (accept_3_2 58 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 149 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 149 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 56 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 149 278 (accept_3_2 55 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 149 278 (Polychromatic418967fa.accept_10_4_9_8_1_125 54 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 149 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 53 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 149 278 (accept_3_2 52 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 51 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 149 278
  (Polychromatic418967fa.accept_13_11_6_5_1_2339 50 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 149 278 (accept_3_2 49 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 149 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 48 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 47 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 149 278 (accept_3_2 46 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 149 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 149 278
  (Polychromatic418967fa.accept_10_4_9_8_1_125 44 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 149 278 (accept_3_2 43 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 149 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 42 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 149 278 (Polychromatic418967fa.accept_10_1_9_8_1_123 41 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 149 278 (accept_3_2 40 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 39 149 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 149 278
  (Polychromatic418967fa.accept_7_3_2_5_1_147 38 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 149 278 (accept_3_2 37 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 149 278 (Polychromatic418967fa.accept_13_10_6_5_1_2297 36 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 35 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 149 278 (accept_3_2 34 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 149 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 149 278
  (Polychromatic418967fa.accept_7_4_2_5_1_527 32 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 149 278 (accept_3_2 31 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 149 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 30 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 149 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 29 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 149 278 (accept_3_2 28 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 27 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 149 278
  (Polychromatic418967fa.accept_19_7_16_12_1_10556 26 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 149 278 (accept_3_2 25 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 149 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 24 149 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 23 149 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 149 278 (accept_3_2 22 149 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 149 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 21
  149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 149 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 20 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 149 278 (accept_3_2 19 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 149 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 18 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 149 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 17 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 149 278 (accept_3_2 16 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 15 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 149 278
  (Polychromatic418967fa.accept_10_4_9_8_1_125 14 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 149 278 (accept_3_2 13 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 149 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 12 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 11 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 149 278 (accept_3_2 10 149 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 149 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 149 278
  (Polychromatic418967fa.accept_11_8_6_3_1_661 8 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 149 278 (accept_3_2 7 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  149 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 6 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 149 278 (Polychromatic418967fa.accept_15_5_14_8_1_1376 5 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 149 278 (accept_3_2 4 149 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 149 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 3 149 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 149 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 2 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 149 278 (accept_3_2 1 149 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 149
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 131 148 278 (Eq.refl Bool.true) (allA_of_3_0 131 148 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 132 147 278 (Eq.refl Bool.true) (allA_succ_of_accept 131 147 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 131 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 130 147 278 (accept_3_2 130 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  129 147 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 129 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 128 147 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 128 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 147 278 (accept_3_2 127 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 126 147 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 126 147
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 147 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 125 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 147 278 (accept_3_2 124 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 147 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 123 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 147 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 122 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 147 278 (accept_3_2 121 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 147 278 (Polychromatic418967fa.accept_18_12_3_8_1_6817 120
  147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 147 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 119 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 147 278 (accept_3_2 118 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 147 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 117 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 147 278 (Polychromatic418967fa.accept_13_12_4_5_1_1637 116 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 147 278 (accept_3_2 115 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 147 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 114 147
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 147 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 113 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 147 278 (accept_3_2 112 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 147 278 (Polychromatic418967fa.accept_19_16_14_12_1_6261 111 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 110 147 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 110 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 147 278 (accept_3_2 109 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 147 278 (Polychromatic418967fa.accept_15_3_12_8_1_738 108 147
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 147 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 107 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 147 278 (accept_3_2 106 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 147 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 105 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 147 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 104 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 147 278 (accept_3_2 103 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 147 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 102 147
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 147 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 101 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 147 278 (accept_3_2 100 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 147 278 (Polychromatic418967fa.accept_10_9_7_8_1_1184 99 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 147 278 (Polychromatic418967fa.accept_16_2_3_6_1_3372 98 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 147 278 (accept_3_2 97 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 147 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 96 147 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 147 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 95 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 147 278 (accept_3_2 94 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 147 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 93 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 147 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 92 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 147 278 (accept_3_2 91 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 147 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 90 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 147 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 89 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 147 278 (accept_3_2 88 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 147 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 87 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 147 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 86 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 147 278 (accept_3_2 85 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 147 278 (Polychromatic418967fa.accept_11_7_4_3_1_302 84 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 147 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 83 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 147 278 (accept_3_2 82 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 147 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 81 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 147 278 (Polychromatic418967fa.accept_13_2_4_5_1_3152 80 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 147 278 (accept_3_2 79 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 147 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 78 147 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 147 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 77 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 147 278 (accept_3_2 76 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 147 278 (Polychromatic418967fa.accept_10_5_7_8_1_1176 75 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 147 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 74 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 147 278 (accept_3_2 73 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 147 278 (Polychromatic418967fa.accept_14_2_7_12_1_1485 72 147 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 147 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 71 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 147 278 (accept_3_2 70 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 147 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 69 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 147 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 68 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 147 278 (accept_3_2 67 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 147 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 66 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 147 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 65 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 147 278 (accept_3_2 64 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 147 278 (Polychromatic418967fa.accept_15_3_12_8_1_738 63 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 147 278 (Polychromatic418967fa.accept_11_7_4_3_1_302 62 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 147 278 (accept_3_2 61 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 147 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 60 147 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 147 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 59 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 147 278 (accept_3_2 58 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 147 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 57 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 147 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 56 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 147 278 (accept_3_2 55 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 147 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 54 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 147 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 53 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 147 278 (accept_3_2 52 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 147 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 51 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 147 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 50 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 147 278 (accept_3_2 49 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 147 278 (Polychromatic418967fa.accept_13_9_4_5_1_1651 48 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 147 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 47 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 147 278 (accept_3_2 46 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 147 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 45 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 147 278 (Polychromatic418967fa.accept_14_2_7_12_1_1485 44 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 147 278 (accept_3_2 43 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 147 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 42 147 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 147 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 41 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 147 278 (accept_3_2 40 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 147 278 (Polychromatic418967fa.accept_10_9_7_8_1_1184 39 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 147 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 38 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 147 278 (accept_3_2 37 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 147 278 (Polychromatic418967fa.accept_13_10_4_5_1_2331 36 147 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 147 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 35 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 147 278 (accept_3_2 34 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 147 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 33 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 147 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 32 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 147 278 (accept_3_2 31 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 147 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 30 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 147 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 29 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 147 278 (accept_3_2 28 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 147 278 (Polychromatic418967fa.accept_13_1_4_5_1_113 27 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 147 278 (Polychromatic418967fa.accept_15_11_12_8_1_739 26 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 147 278 (accept_3_2 25 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 147 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 24 147 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 147 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 23 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 147 278 (accept_3_2 22 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 147 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 21 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 147 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 20 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 147 278 (accept_3_2 19 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 147 278 (Polychromatic418967fa.accept_11_7_4_3_1_302 18 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 147 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 17 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 147 278 (accept_3_2 16 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 147 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 15 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 147 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 14 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 147 278 (accept_3_2 13 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 147 278 (Polychromatic418967fa.accept_13_12_4_5_1_1637 12 147 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 147 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 11 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 147 278 (accept_3_2 10 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  147 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 9 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 147 278 (Polychromatic418967fa.accept_25_8_22_3_1_11821 8 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 147 278 (accept_3_2 7 147 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 147 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 6 147 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 147 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 5 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 147 278 (accept_3_2 4 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  147 278 (Polychromatic418967fa.accept_15_3_12_8_1_738 3 147 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 147 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 2 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 147 278 (accept_3_2 1 147 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 147
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 133 146 278 (Eq.refl Bool.true) (allA_succ_of_gcd 132 146 278 2 66 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 131 146 278
  (Polychromatic418967fa.accept_9_5_2_8_1_109 131 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 130 146 278 2 65 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 129 146 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 129 146 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 128 146 278 2 64 73 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 127 146 278 (accept_3_2 127 146 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 126 146 278 2 63 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 125 146 278
  (Polychromatic418967fa.accept_13_8_3_5_1_1636 125 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 124 146 278 2 62 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 123 146 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 123 146 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 122 146 278 2 61 73 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 121 146 278 (accept_3_2 121 146 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 120 146 278 2 60 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 119 146 278
  (Polychromatic418967fa.accept_13_2_3_5_1_2294 119 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 118 146 278 2 59 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 117 146 278 (Polychromatic418967fa.accept_15_12_11_8_1_1392 117 146 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 116 146 278 2 58 73 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 146 278 (accept_3_2 115 146 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 114 146 278 2 57 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 146 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 113 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 146 278 2 56 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 146 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 111 146 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 146 278 2 55 73 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 146 278 (accept_3_2 109 146 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 146 278 2 54 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 146 278
  (Polychromatic418967fa.accept_16_11_2_6_1_1435 107 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 106 146 278 2 53 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 105 146 278 (Polychromatic418967fa.accept_9_6_2_8_1_592 105 146 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 146 278 2 52 73 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 146 278 (accept_3_2 103 146 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 146 278 2 51 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 146 278
  (Polychromatic418967fa.accept_17_16_10_6_1_7313 101 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 100 146 278 2 50 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 99 146 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 99 146 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 146 278 2 49 73 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 146 278 (accept_3_2 97 146 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 146 278 2 48 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 146 278
  (Polychromatic418967fa.accept_7_4_6_5_1_141 95 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 146 278 2 47 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 146 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 93 146 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 146 278 2 46 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 146 278 (accept_3_2 91 146 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 146 278 2 45 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 146 278 (Polychromatic418967fa.accept_13_11_3_5_1_982
  89 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 146 278 2 44 73 139
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 146 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 87 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 146 278 2 43 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 146 278 (accept_3_2 85 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 146 278 2 42 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 146 278 (Polychromatic418967fa.accept_10_3_6_8_1_1169 83 146 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 146 278 2 41 73 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 146 278
  (Polychromatic418967fa.accept_7_4_6_5_1_141 81 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 146 278 2 40 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 146 278 (accept_3_2 79 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 146 278 2 39 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 146 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 77 146 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 146 278 2 38 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 146 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 75 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 146 278 2 37 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 146 278 (accept_3_2 73 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 146 278 2 36 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 146 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 71 146 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 146 278 2 35 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 146 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 69 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 146 278 2 34 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 146 278 (accept_3_2 67 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 146 278 2 33 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 146 278 (Polychromatic418967fa.accept_15_5_11_8_1_1391 65 146 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 146 278 2 32 73 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 146 278
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 63 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 146 278 2 31 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 146 278 (accept_3_2 61 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 146 278 2 30 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 146 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 59 146 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 146 278 2 29 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 146 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 57 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 146 278 2 28 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 146 278 (accept_3_2 55 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 146 278 2 27 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 146 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 53 146 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 146 278 2 26 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 146 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 51 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 146 278 2 25 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 146 278 (accept_3_2 49 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 146 278 2 24 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 146 278 (Polychromatic418967fa.accept_13_8_3_5_1_1636 47 146 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 146 278 2 23 73 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 146 278
  (Polychromatic418967fa.accept_13_6_3_5_1_3167 45 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 146 278 2 22 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 146 278 (accept_3_2 43 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 146 278 2 21 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 146 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 41 146 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 146 278 2 20 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 146 278
  (Polychromatic418967fa.accept_7_4_6_5_1_141 39 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 146 278 2 19 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 146 278 (accept_3_2 37 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 146 278 2 18 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 146 278 (Polychromatic418967fa.accept_13_9_3_5_1_1605 35 146 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 146 278 2 17 73 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 146 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 33 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 146 278 2 16 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 146 278 (accept_3_2 31 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 146 278 2 15 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 146 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 29 146 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 146 278 2 14 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 146 278
  (Polychromatic418967fa.accept_13_1_3_5_1_140 27 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 146 278 2 13 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 146 278 (accept_3_2 25 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 146 278 2 12 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 146 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 23 146 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 146 278 2 11 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 146 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 21 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 146 278 2 10 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 146 278 (accept_3_2 19 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 146 278 2 9 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 146 278 (Polychromatic418967fa.accept_16_1_2_6_1_2295 17 146 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 146 278 2 8 73 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 146 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 15 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 146 278 2 7 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 146 278 (accept_3_2 13 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 146 278 2 6 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 146 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 11 146 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 146 278 2 5 73 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 146 278
  (Polychromatic418967fa.accept_13_9_3_5_1_1605 9 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 146 278 2 4 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 146 278 (accept_3_2 7 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 146
  278 2 3 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  146 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 5 146 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 146 278 2 2 73 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 146 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 3 146 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 146 278 2 1 73 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 146 278 (accept_3_2 1 146 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 146
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 134 145 278 (Eq.refl Bool.true) (allA_of_3_0 134 145 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 135 144 278 (Eq.refl Bool.true) (allA_succ_of_gcd 134 144 278 2 67 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 133 144 278 (accept_3_2 133 144 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 132 144 278 2 66 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 131 144 278
  (Polychromatic418967fa.accept_26_1_14_18_1_13513 131 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 130 144 278 2 65 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 129 144 278 (Polychromatic418967fa.accept_10_9_4_8_1_741 129 144 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 128 144 278 2 64 72 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 127 144 278 (accept_3_2 127 144 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 126 144 278 2 63 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 125 144 278
  (Polychromatic418967fa.accept_7_6_4_5_1_314 125 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 124 144 278 2 62 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 123 144 278 (Polychromatic418967fa.accept_11_2_1_3_1_683 123 144 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 122 144 278 2 61 72 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 121 144 278 (accept_3_2 121 144 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 120 144 278 2 60 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 119 144 278
  (Polychromatic418967fa.accept_10_9_4_8_1_741 119 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 118 144 278 2 59 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 117 144 278 (Polychromatic418967fa.accept_17_15_8_6_1_8733 117 144 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 116 144 278 2 58 72 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 144 278 (accept_3_2 115 144 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 114 144 278 2 57 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 144 278
  (Polychromatic418967fa.accept_7_1_4_5_1_35 113 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 144 278 2 56 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 144 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 111 144 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 144 278 2 55 72 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 144 278 (accept_3_2 109 144 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 144 278 2 54 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 144 278
  (Polychromatic418967fa.accept_7_2_4_5_1_313 107 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 144 278 2 53 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 105 144 278 (Polychromatic418967fa.accept_19_10_11_12_1_6114 105 144 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 144 278 2 52 72 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 144 278 (accept_3_2 103 144 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 144 278 2 51 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 144 278
  (Polychromatic418967fa.accept_11_2_1_3_1_683 101 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 144 278 2 50 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 144 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 99 144 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 144 278 2 49 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 144 278 (accept_3_2 97 144 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 144 278 2 48 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 144 278 (Polychromatic418967fa.accept_13_4_1_5_1_1628
  95 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 144 278 2 47 72 139
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 144 278
  (Polychromatic418967fa.accept_7_2_4_5_1_313 93 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 144 278 2 46 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 144 278 (accept_3_2 91 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 144 278 2 45 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 144 278 (Polychromatic418967fa.accept_10_9_4_8_1_741 89 144 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 144 278 2 44 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 144 278
  (Polychromatic418967fa.accept_13_9_1_5_1_964 87 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 144 278 2 43 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 144 278 (accept_3_2 85 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 144 278 2 42 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 144 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 83 144 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 144 278 2 41 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 144 278
  (Polychromatic418967fa.accept_13_3_1_5_1_499 81 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 144 278 2 40 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 144 278 (accept_3_2 79 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 144 278 2 39 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 144 278 (Polychromatic418967fa.accept_13_12_1_5_1_1650 77 144 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 144 278 2 38 72 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 144 278
  (Polychromatic418967fa.accept_19_18_11_12_1_6163 75 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 74 144 278 2 37 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 73 144 278 (accept_3_2 73 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 144 278 2 36 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 144 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 71 144 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 144 278 2 35 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 144 278
  (Polychromatic418967fa.accept_7_6_4_5_1_314 69 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 144 278 2 34 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 144 278 (accept_3_2 67 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 144 278 2 33 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 144 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 65 144 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 144 278 2 32 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 144 278
  (Polychromatic418967fa.accept_15_3_9_8_1_3164 63 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 144 278 2 31 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 144 278 (accept_3_2 61 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 144 278 2 30 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 144 278 (Polychromatic418967fa.accept_10_9_4_8_1_741 59 144 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 144 278 2 29 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 144 278
  (Polychromatic418967fa.accept_7_1_4_5_1_35 57 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 144 278 2 28 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 144 278 (accept_3_2 55 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 144 278 2 27 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 144 278 (Polychromatic418967fa.accept_21_11_18_5_1_8162 53 144 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 144 278 2 26 72 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 144 278
  (Polychromatic418967fa.accept_7_2_4_5_1_313 51 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 144 278 2 25 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 144 278 (accept_3_2 49 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 144 278 2 24 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 144 278 (Polychromatic418967fa.accept_13_8_1_5_1_3176 47 144 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 144 278 2 23 72 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 144 278
  (Polychromatic418967fa.accept_13_6_1_5_1_3988 45 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 144 278 2 22 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 144 278 (accept_3_2 43 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 144 278 2 21 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 144 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 41 144 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 144 278 2 20 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 144 278
  (Polychromatic418967fa.accept_10_9_4_8_1_741 39 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 144 278 2 19 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 144 278 (accept_3_2 37 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 144 278 2 18 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 144 278 (Polychromatic418967fa.accept_11_2_1_3_1_683 35 144 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 144 278 2 17 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 144 278
  (Polychromatic418967fa.accept_15_3_9_8_1_3164 33 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 144 278 2 16 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 144 278 (accept_3_2 31 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 144 278 2 15 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 144 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 29 144 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 144 278 2 14 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 144 278
  (Polychromatic418967fa.accept_7_6_4_5_1_314 27 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 144 278 2 13 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 144 278 (accept_3_2 25 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 144 278 2 12 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 144 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 23 144 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 144 278 2 11 72 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 144 278
  (Polychromatic418967fa.accept_13_8_1_5_1_3176 21 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 144 278 2 10 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 144 278 (accept_3_2 19 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 144 278 2 9 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 144 278 (Polychromatic418967fa.accept_13_4_1_5_1_1628 17 144 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 144 278 2 8 72 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 144 278
  (Polychromatic418967fa.accept_7_1_4_5_1_35 15 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 144 278 2 7 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 144 278 (accept_3_2 13 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 144 278 2 6 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 144 278 (Polychromatic418967fa.accept_21_11_18_5_1_8162 11 144 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 144 278 2 5 72 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 144 278
  (Polychromatic418967fa.accept_7_2_4_5_1_313 9 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 144 278 2 4 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 144 278 (accept_3_2 7 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 144
  278 2 3 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  144 278 (Polychromatic418967fa.accept_19_5_11_12_1_11765 5 144 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 144 278 2 2 72 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 144 278 (Polychromatic418967fa.accept_13_3_1_5_1_499 3 144 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 144 278 2 1 72 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 144 278 (accept_3_2 1 144 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 144
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 136 143 278 (Eq.refl Bool.true) (allA_succ_of_accept 135 143 278
  (Polychromatic418967fa.accept_6_3_5_2_1_12 135 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 134 143 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 134 143 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 133 143 278 (accept_3_2 133 143 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 132 143 278 (Polychromatic418967fa.accept_17_13_7_6_1_827 132 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 131 143 278
  (Polychromatic418967fa.accept_10_1_3_8_1_136 131 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 130 143 278 (accept_3_2 130 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  129 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 129 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 128 143 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 128 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 143 278 (accept_3_2 127 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 126 143 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 126 143
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 143 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 125 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 143 278 (accept_3_2 124 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 143 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 123 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 143 278 (Polychromatic418967fa.accept_19_8_10_12_1_10528 122 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 143 278 (accept_3_2 121 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 143 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 120 143
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 143 278
  (Polychromatic418967fa.accept_16_7_15_6_1_1428 119 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 118 143 278 (accept_3_2 118 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 117 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 117 143 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 143 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 116 143
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 143 278 (accept_3_2 115 143
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 143 278
  (Polychromatic418967fa.accept_7_2_3_5_1_34 114 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 113 143 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 143 278 (accept_3_2 112 143 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 143 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 111 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 143 278
  (Polychromatic418967fa.accept_18_2_17_8_1_1893 110 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 143 278 (accept_3_2 109 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 108 143 278 (Polychromatic418967fa.accept_20_8_3_18_1_11485 108 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 143 278 (Polychromatic418967fa.accept_7_2_3_5_1_34
  107 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 143 278 (accept_3_2
  106 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 143 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 105 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 143 278 (Polychromatic418967fa.accept_12_8_11_2_1_1277 104 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 143 278 (accept_3_2 103 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 102 143 278 (Polychromatic418967fa.accept_20_2_3_18_1_8645 102 143 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 143 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 101 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 143 278 (accept_3_2 100 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 143 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 99 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 143 278 (Polychromatic418967fa.accept_17_13_7_6_1_827 98 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 143 278 (accept_3_2 97 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 143 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 96 143
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 143 278
  (Polychromatic418967fa.accept_10_5_3_8_1_1165 95 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 143 278 (accept_3_2 94 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 93 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 143 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 92 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 143 278 (accept_3_2 91 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 143 278 (Polychromatic418967fa.accept_19_14_10_12_1_4809 90 143 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 143 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 89 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 143 278 (accept_3_2 88 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 143 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 87 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 143 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 86 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 143 278 (accept_3_2 85 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 143 278 (Polychromatic418967fa.accept_17_16_7_6_1_7343 84 143 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 143 278
  (Polychromatic418967fa.accept_24_11_23_14_1_12035 83 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 143 278 (accept_3_2 82 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 81 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 81 143 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 143 278 (Polychromatic418967fa.accept_12_8_11_2_1_1277 80 143
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 143 278 (accept_3_2 79 143
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 143 278
  (Polychromatic418967fa.accept_7_1_3_5_1_33 78 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 77 143 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 143 278 (accept_3_2 76 143 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 143 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 75 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 143 278
  (Polychromatic418967fa.accept_18_2_17_8_1_1893 74 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 143 278 (accept_3_2 73 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 143 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 72 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 143 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 71 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 143 278 (accept_3_2 70 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 69 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 143 278
  (Polychromatic418967fa.accept_12_8_11_2_1_1277 68 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 143 278 (accept_3_2 67 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 143 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 66 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 65 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 143 278 (accept_3_2 64 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 143 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 143 278
  (Polychromatic418967fa.accept_20_2_3_18_1_8645 62 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 143 278 (accept_3_2 61 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 143 278 (Polychromatic418967fa.accept_19_3_10_12_1_6217 60 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 143 278 (Polychromatic418967fa.accept_18_5_17_8_1_2984 59 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 143 278 (accept_3_2 58 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 57 143 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 143 278
  (Polychromatic418967fa.accept_10_6_3_8_1_1660 56 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 143 278 (accept_3_2 55 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 143 278 (Polychromatic418967fa.accept_21_12_17_5_1_17058 54 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 53 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 53 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 143 278 (accept_3_2 52 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 143 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 51 143 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 143 278
  (Polychromatic418967fa.accept_7_1_3_5_1_33 50 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 143 278 (accept_3_2 49 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 143 278 (Polychromatic418967fa.accept_17_14_7_6_1_11222 48 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 143 278 (Polychromatic418967fa.accept_14_5_3_12_1_324 47 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 143 278 (accept_3_2 46 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 45 143 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 143 278
  (Polychromatic418967fa.accept_7_2_3_5_1_34 44 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 143 278 (accept_3_2 43 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 143 278 (Polychromatic418967fa.accept_20_2_3_18_1_8645 42 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 41 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 143 278 (accept_3_2 40 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 143 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 143 278
  (Polychromatic418967fa.accept_18_2_17_8_1_1893 38 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 143 278 (accept_3_2 37 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 143 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 36 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 143 278 (Polychromatic418967fa.accept_10_5_3_8_1_1165 35 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 143 278 (accept_3_2 34 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 33 143 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 143 278
  (Polychromatic418967fa.accept_12_8_11_2_1_1277 32 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 143 278 (accept_3_2 31 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 143 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 30 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 29 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 143 278 (accept_3_2 28 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 143 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 143 278
  (Polychromatic418967fa.accept_10_6_3_8_1_1660 26 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 143 278 (accept_3_2 25 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 143 278 (Polychromatic418967fa.accept_22_2_11_14_1_7783 24 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 143 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 23 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 143 278 (accept_3_2 22 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 21 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 143 278
  (Polychromatic418967fa.accept_12_8_11_2_1_1277 20 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 143 278 (accept_3_2 19 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 143 278 (Polychromatic418967fa.accept_23_18_5_2_1_12323 18 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 17 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 143 278 (accept_3_2 16 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 143 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 143 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 143 278
  (Polychromatic418967fa.accept_17_14_7_6_1_11222 14 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 143 278 (accept_3_2 13 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 143 278 (Polychromatic418967fa.accept_21_12_17_5_1_17058 12 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 143 278 (Polychromatic418967fa.accept_10_1_3_8_1_136
  11 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 143 278 (accept_3_2 10
  143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 143 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 9 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 143 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 8 143 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 143 278 (accept_3_2 7 143 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 143 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 6 143 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 143 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 5
  143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 143 278 (accept_3_2 4 143
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 143 278 (Polychromatic418967fa.accept_6_3_5_2_1_12
  3 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 143 278
  (Polychromatic418967fa.accept_7_2_3_5_1_34 2 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 143 278 (accept_3_2 1 143 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 143
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 137 142 278 (Eq.refl Bool.true) (allA_of_3_0 137 142 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 138 141 278 (Eq.refl Bool.true) (allA_succ_of_accept 137 141 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 137 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 136 141 278 (accept_3_2 136 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  135 141 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 135 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 134 141 278 (Polychromatic418967fa.accept_15_14_6_8_1_1410 134 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 133 141 278 (accept_3_2 133 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 132 141 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 132 141
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 131 141 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 131 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 130 141 278 (accept_3_2 130 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  129 141 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 129 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 128 141 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 128 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 141 278 (accept_3_2 127 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 126 141 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 126 141
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 141 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 125 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 141 278 (accept_3_2 124 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 141 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 123 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 141 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 122 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 141 278 (accept_3_2 121 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 141 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 120 141
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 141 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 119 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 141 278 (accept_3_2 118 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 141 278 (Polychromatic418967fa.accept_20_17_1_18_1_11536 117 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 116 141 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 116 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 141 278 (accept_3_2 115 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 141 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 114 141
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 141 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 113 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 141 278 (accept_3_2 112 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 141 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 111 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 141 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 110 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 141 278 (accept_3_2 109 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 141 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 108 141
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 141 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 107 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 141 278 (accept_3_2 106 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 141 278 (Polychromatic418967fa.accept_11_6_9_3_1_1103 105 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 141 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 104 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 141 278 (accept_3_2 103 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 141 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 102 141
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 141 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 101 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 141 278 (accept_3_2 100 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 141 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 99 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 141 278 (Polychromatic418967fa.accept_13_7_11_5_1_2302 98 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 141 278 (accept_3_2 97 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 141 278 (Polychromatic418967fa.accept_17_11_5_6_1_4928 96 141
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 141 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 95 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 141 278 (accept_3_2 94 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 141 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 93 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 141 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 92 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 141 278 (accept_3_2 91 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 141 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 90 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 141 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 89 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 141 278 (accept_3_2 88 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 141 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 87 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 141 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 86 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 141 278 (accept_3_2 85 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 141 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 84 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 141 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 83 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 141 278 (accept_3_2 82 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 141 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 81 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 141 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 80 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 141 278 (accept_3_2 79 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 141 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 78 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 141 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 77 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 141 278 (accept_3_2 76 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 141 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 75 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 141 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 74 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 141 278 (accept_3_2 73 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 141 278 (Polychromatic418967fa.accept_11_6_9_3_1_1103 72 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 141 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 71 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 141 278 (accept_3_2 70 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 141 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 69 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 141 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 68 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 141 278 (accept_3_2 67 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 141 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 66 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 141 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 65 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 141 278 (accept_3_2 64 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 141 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 63 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 141 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 62 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 141 278 (accept_3_2 61 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 141 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 60 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 141 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 59 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 141 278 (accept_3_2 58 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 141 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 57 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 141 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 56 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 141 278 (accept_3_2 55 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 141 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 54 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 141 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 53 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 141 278 (accept_3_2 52 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 141 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 51 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 141 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 50 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 141 278 (accept_3_2 49 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 141 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 48 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 141 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 47 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 141 278 (accept_3_2 46 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 141 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 45 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 141 278 (Polychromatic418967fa.accept_15_14_6_8_1_1410 44 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 141 278 (accept_3_2 43 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 141 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 42 141
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 141 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 41 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 141 278 (accept_3_2 40 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 141 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 39 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 141 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 38 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 141 278 (accept_3_2 37 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 141 278 (Polychromatic418967fa.accept_16_4_13_6_1_4417 36 141 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 141 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 35 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 141 278 (accept_3_2 34 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 141 278 (Polychromatic418967fa.accept_10_3_1_8_1_132 33 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 141 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 32 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 141 278 (accept_3_2 31 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 141 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 30 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 141 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 29 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 141 278 (accept_3_2 28 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 141 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 27 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 141 278 (Polychromatic418967fa.accept_19_7_8_12_1_9107 26 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 141 278 (accept_3_2 25 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 141 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 24 141 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 141 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 23 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 141 278 (accept_3_2 22 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 141 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 21 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 141 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 20 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 141 278 (accept_3_2 19 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 141 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 18 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 141 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 17 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 141 278 (accept_3_2 16 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 141 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 15 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 141 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 14 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 141 278 (accept_3_2 13 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 141 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 12 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 141 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 11 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 141 278 (accept_3_2 10 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  141 278 (Polychromatic418967fa.accept_10_9_1_8_1_755 9 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 141 278 (Polychromatic418967fa.accept_20_8_1_18_1_7103 8 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 141 278 (accept_3_2 7 141 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 141 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 6 141 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 141 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 5 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 141 278 (accept_3_2 4 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  141 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 3 141 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 141 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 2 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 141 278 (accept_3_2 1 141 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 141
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 139 140 278 (Eq.refl Bool.true) (allA_succ_of_gcd 138 140 278 2 69 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 137 140 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 137 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 136 140 278 2 68 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 135 140 278 (Polychromatic418967fa.accept_21_9_14_5_1_8160 135 140 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 134 140 278 2 67 70 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 133 140 278 (accept_3_2 133 140 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 132 140 278 2 66 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 131 140 278
  (Polychromatic418967fa.accept_12_11_8_2_1_1274 131 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 130 140 278 2 65 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 129 140 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 129 140 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 128 140 278 2 64 70 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 127 140 278 (accept_3_2 127 140 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 126 140 278 2 63 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 125 140 278
  (Polychromatic418967fa.accept_12_5_8_2_1_309 125 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 124 140 278 2 62 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 123 140 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 123 140 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 122 140 278 2 61 70 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 121 140 278 (accept_3_2 121 140 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 120 140 278 2 60 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 119 140 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 119 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 118 140 278 2 59 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 117 140 278 (Polychromatic418967fa.accept_15_12_5_8_1_5247 117 140 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 116 140 278 2 58 70 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 140 278 (accept_3_2 115 140 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 114 140 278 2 57 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 140 278
  (Polychromatic418967fa.accept_12_5_8_2_1_309 113 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 140 278 2 56 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 140 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 111 140 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 140 278 2 55 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 140 278 (accept_3_2 109 140 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 140 278 2 54 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 140 278
  (Polychromatic418967fa.accept_12_11_8_2_1_1274 107 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 106 140 278 2 53 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 105 140 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 105 140 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 140 278 2 52 70 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 140 278 (accept_3_2 103 140 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 140 278 2 51 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 140 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 101 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 140 278 2 50 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 140 278 (Polychromatic418967fa.accept_13_8_10_5_1_977 99 140 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 140 278 2 49 70 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 140 278 (accept_3_2 97 140 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 140 278 2 48 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 140 278
  (Polychromatic418967fa.accept_12_11_8_2_1_1274 95 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 94 140 278 2 47 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 93 140 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 93 140 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 140 278 2 46 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 140 278 (accept_3_2 91 140 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 90 140 278 2 45 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 89 140 278 (Polychromatic418967fa.accept_12_5_8_2_1_309
  89 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 140 278 2 44 70 139
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 140 278
  (Polychromatic418967fa.accept_9_6_5_8_1_598 87 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 140 278 2 43 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 140 278 (accept_3_2 85 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 140 278 2 42 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 140 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 83 140 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 140 278 2 41 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 140 278
  (Polychromatic418967fa.accept_19_5_7_12_1_2252 81 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 140 278 2 40 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 140 278 (accept_3_2 79 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 140 278 2 39 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 140 278 (Polychromatic418967fa.accept_12_5_8_2_1_309 77 140 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 140 278 2 38 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 140 278
  (Polychromatic418967fa.accept_9_3_5_8_1_99 75 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 140 278 2 37 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 140 278 (accept_3_2 73 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 140 278 2 36 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 140 278 (Polychromatic418967fa.accept_11_5_8_3_1_66 71 140 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 140 278 2 35 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 140 278
  (Polychromatic418967fa.accept_9_6_5_8_1_598 69 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 140 278 2 34 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 140 278 (accept_3_2 67 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 140 278 2 33 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 140 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 65 140 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 140 278 2 32 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 140 278
  (Polychromatic418967fa.accept_15_3_5_8_1_1387 63 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 140 278 2 31 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 140 278 (accept_3_2 61 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 140 278 2 30 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 140 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 59 140 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 140 278 2 29 70 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 140 278
  (Polychromatic418967fa.accept_9_3_5_8_1_99 57 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 140 278 2 28 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 140 278 (accept_3_2 55 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 140 278 2 27 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 140 278 (Polychromatic418967fa.accept_12_5_8_2_1_309 53 140 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 140 278 2 26 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 140 278
  (Polychromatic418967fa.accept_9_6_5_8_1_598 51 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 140 278 2 25 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 140 278 (accept_3_2 49 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 140 278 2 24 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 140 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 47 140 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 140 278 2 23 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 140 278
  (Polychromatic418967fa.accept_13_6_10_5_1_1648 45 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 140 278 2 22 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 140 278 (accept_3_2 43 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 140 278 2 21 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 140 278 (Polychromatic418967fa.accept_12_5_8_2_1_309 41 140 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 140 278 2 20 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 140 278
  (Polychromatic418967fa.accept_9_3_5_8_1_99 39 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 140 278 2 19 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 140 278 (accept_3_2 37 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 140 278 2 18 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 140 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 35 140 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 140 278 2 17 70 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 140 278
  (Polychromatic418967fa.accept_9_6_5_8_1_598 33 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 140 278 2 16 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 140 278 (accept_3_2 31 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 140 278 2 15 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 140 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 29 140 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 140 278 2 14 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 140 278
  (Polychromatic418967fa.accept_11_5_8_3_1_66 27 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 140 278 2 13 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 140 278 (accept_3_2 25 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 140 278 2 12 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 140 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 23 140 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 140 278 2 11 70 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 140 278
  (Polychromatic418967fa.accept_9_3_5_8_1_99 21 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 140 278 2 10 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 140 278 (accept_3_2 19 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 140 278 2 9 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 140 278 (Polychromatic418967fa.accept_11_6_8_3_1_2236 17 140 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 140 278 2 8 70 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 140 278
  (Polychromatic418967fa.accept_9_6_5_8_1_598 15 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 140 278 2 7 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 140 278 (accept_3_2 13 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 140 278 2 6 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 140 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 11 140 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 140 278 2 5 70 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 140 278
  (Polychromatic418967fa.accept_21_9_14_5_1_8160 9 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 140 278 2 4 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 140 278 (accept_3_2 7 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 140
  278 2 3 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  140 278 (Polychromatic418967fa.accept_11_5_8_3_1_66 5 140 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 140 278 2 2 70 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 140 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 3 140 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 140 278 2 1 70 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 140 278 (accept_3_2 1 140 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 140
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 139 278 (allA_of_3_0 139 139 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 138 278
  (allA_succ_of_accept 137 138 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 137 138 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 136 138 278 2 68 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 135 138 278 (Polychromatic418967fa.accept_12_3_6_2_1_747
  135 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 134 138 278 2 67 69 139
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 133 138 278
  (accept_3_2 133 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 132 138 278 2 66 69 139 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 131 138 278
  (Polychromatic418967fa.accept_9_5_3_8_1_316 131 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 130 138 278 2 65 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 129 138 278 (Polychromatic418967fa.accept_11_8_6_3_1_661 129 138 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 128 138 278 2 64 69 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 127 138 278 (accept_3_2 127 138 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 126 138 278 2 63 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 125 138 278
  (Polychromatic418967fa.accept_15_5_3_8_1_748 125 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 124 138 278 2 62 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 123 138 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 123 138 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 122 138 278 2 61 69 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 121 138 278 (accept_3_2 121 138 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 120 138 278 2 60 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 119 138 278
  (Polychromatic418967fa.accept_9_2_3_8_1_318 119 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 118 138 278 2 59 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 117 138 278 (Polychromatic418967fa.accept_12_9_6_2_1_1273 117 138 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 116 138 278 2 58 69 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 138 278 (accept_3_2 115 138 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 114 138 278 2 57 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 138 278
  (Polychromatic418967fa.accept_9_5_3_8_1_316 113 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 138 278 2 56 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 138 278 (Polychromatic418967fa.accept_12_3_6_2_1_747 111 138 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 138 278 2 55 69 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 138 278 (accept_3_2 109 138 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 138 278 2 54 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 138 278
  (Polychromatic418967fa.accept_11_8_6_3_1_661 107 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 138 278 2 53 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 105 138 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 105 138 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 138 278 2 52 69 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 138 278 (accept_3_2 103 138 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 138 278 2 51 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 138 278
  (Polychromatic418967fa.accept_9_2_3_8_1_318 101 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 138 278 2 50 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 138 278 (Polychromatic418967fa.accept_12_3_6_2_1_747 99 138 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 138 278 2 49 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 138 278 (accept_3_2 97 138 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 138 278 2 48 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 138 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 95
  138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 138 278 2 47 69 139 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 138 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 93 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 138 278 2 46 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 138 278 (accept_3_2 91 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 138 278 2 45 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 138 278 (Polychromatic418967fa.accept_17_4_2_6_1_2629 89 138 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 138 278 2 44 69 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 138 278
  (Polychromatic418967fa.accept_9_6_3_8_1_595 87 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 138 278 2 43 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 138 278 (accept_3_2 85 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 138 278 2 42 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 138 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 83 138 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 138 278 2 41 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 138 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 81 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 138 278 2 40 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 138 278 (accept_3_2 79 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 138 278 2 39 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 138 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 77 138 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 138 278 2 38 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 138 278
  (Polychromatic418967fa.accept_11_9_6_3_1_1668 75 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 138 278 2 37 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 138 278 (accept_3_2 73 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 138 278 2 36 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 138 278 (Polychromatic418967fa.accept_15_11_3_8_1_750 71 138 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 138 278 2 35 69 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 138 278
  (Polychromatic418967fa.accept_9_6_3_8_1_595 69 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 138 278 2 34 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 138 278 (accept_3_2 67 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 138 278 2 33 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 138 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 65 138 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 138 278 2 32 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 138 278
  (Polychromatic418967fa.accept_11_8_6_3_1_661 63 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 138 278 2 31 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 138 278 (accept_3_2 61 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 138 278 2 30 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 138 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 59 138 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 138 278 2 29 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 138 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 57 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 138 278 2 28 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 138 278 (accept_3_2 55 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 138 278 2 27 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 138 278 (Polychromatic418967fa.accept_11_9_6_3_1_1668 53 138 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 138 278 2 26 69 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 138 278
  (Polychromatic418967fa.accept_9_6_3_8_1_595 51 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 138 278 2 25 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 138 278 (accept_3_2 49 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 138 278 2 24 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 138 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 47 138 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 138 278 2 23 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 138 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 45 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 138 278 2 22 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 138 278 (accept_3_2 43 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 138 278 2 21 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 138 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 41 138 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 138 278 2 20 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 138 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 39 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 138 278 2 19 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 138 278 (accept_3_2 37 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 138 278 2 18 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 138 278 (Polychromatic418967fa.accept_15_5_3_8_1_748 35 138 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 138 278 2 17 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 138 278
  (Polychromatic418967fa.accept_9_6_3_8_1_595 33 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 138 278 2 16 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 138 278 (accept_3_2 31 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 138 278 2 15 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 138 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 29 138 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 138 278 2 14 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 138 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 27 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 138 278 2 13 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 138 278 (accept_3_2 25 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 138 278 2 12 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 138 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 23 138 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 138 278 2 11 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 138 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 21 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 138 278 2 10 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 138 278 (accept_3_2 19 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 138 278 2 9 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 138 278 (Polychromatic418967fa.accept_19_17_5_12_1_4753 17 138 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 138 278 2 8 69 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 138 278
  (Polychromatic418967fa.accept_9_6_3_8_1_595 15 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 138 278 2 7 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 138 278 (accept_3_2 13 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 138 278 2 6 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 138 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 11 138 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 138 278 2 5 69 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 138 278
  (Polychromatic418967fa.accept_11_9_6_3_1_1668 9 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 138 278 2 4 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 138 278 (accept_3_2 7 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 138
  278 2 3 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  138 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 5 138 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 138 278 2 2 69 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 138 278 (Polychromatic418967fa.accept_12_3_6_2_1_747 3 138 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 138 278 2 1 69 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 138 278 (accept_3_2 1 138 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 138
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 137 278 (allA_succ_of_accept 136 137 278 (accept_3_2 136 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 135 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 135 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 134 137 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 134 137
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 133 137 278 (accept_3_2 133 137
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 132 137 278
  (Polychromatic418967fa.accept_7_6_4_5_1_314 132 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 131 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 131 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 130 137 278 (accept_3_2 130 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 129 137 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 129 137 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 128 137 278
  (Polychromatic418967fa.accept_7_2_4_5_1_313 128 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 127 137 278 (accept_3_2 127 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  126 137 278 (Polychromatic418967fa.accept_15_6_2_8_1_2223 126 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 125 137 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 125 137 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 137 278 (accept_3_2 124 137 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 123 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 123 137
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 137 278
  (Polychromatic418967fa.accept_9_5_2_8_1_109 122 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 121 137 278 (accept_3_2 121 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  120 137 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 120 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 119 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 119 137 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 137 278 (accept_3_2 118 137 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 137 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 117 137
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 137 278
  (Polychromatic418967fa.accept_12_8_5_2_1_746 116 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 137 278 (accept_3_2 115 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 137 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 114 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 137 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 113 137 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 137 278 (accept_3_2 112 137 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 111 137
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 137 278
  (Polychromatic418967fa.accept_20_10_17_18_1_7120 110 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 137 278 (accept_3_2 109 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 108 137 278 (Polychromatic418967fa.accept_32_12_9_22_1_17057 108 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62
  107 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 137 278 (accept_3_2
  106 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 137 278
  (Polychromatic418967fa.accept_6_3_5_2_1_12 105 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 137 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 104 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 137 278 (accept_3_2 103 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 137 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 102 137 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 137 278
  (Polychromatic418967fa.accept_19_6_4_12_1_6193 101 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 137 278 (accept_3_2 100 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 99 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 137 278 (Polychromatic418967fa.accept_16_2_9_6_1_4441 98 137
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 137 278 (accept_3_2 97 137
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 137 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 96 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 95 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 137 278 (accept_3_2 94 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 137 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 93 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 137 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 92
  137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 137 278 (accept_3_2 91
  137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 137 278
  (Polychromatic418967fa.accept_7_6_4_5_1_314 90 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 137 278 (Polychromatic418967fa.accept_10_9_7_8_1_1184 89 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 137 278 (accept_3_2 88 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 87 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 137 278 (Polychromatic418967fa.accept_7_2_4_5_1_313
  86 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 137 278 (accept_3_2 85
  137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 137 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 84 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 83 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 137 278 (accept_3_2 82 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 137 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 81 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 137 278 (Polychromatic418967fa.accept_12_8_5_2_1_746
  80 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 137 278 (accept_3_2 79
  137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 137 278
  (Polychromatic418967fa.accept_7_1_4_5_1_35 78 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 137 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 77 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 137 278 (accept_3_2 76 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 75 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 137 278 (Polychromatic418967fa.accept_11_8_5_3_1_694
  74 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 137 278 (accept_3_2 73
  137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 137 278
  (Polychromatic418967fa.accept_7_2_4_5_1_313 72 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 71 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 137 278 (accept_3_2 70 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 137 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 69 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 137 278 (Polychromatic418967fa.accept_9_5_2_8_1_109
  68 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 137 278 (accept_3_2 67
  137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 137 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 66 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 137 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 65 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 137 278 (accept_3_2 64 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 63 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 137 278 (Polychromatic418967fa.accept_7_6_4_5_1_314
  62 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 137 278 (accept_3_2 61
  137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 137 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 60 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 59 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 137 278 (accept_3_2 58 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 137 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 137 278 (Polychromatic418967fa.accept_12_8_5_2_1_746
  56 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 137 278 (accept_3_2 55
  137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 137 278
  (Polychromatic418967fa.accept_13_2_7_5_1_3189 54 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 137 278 (Polychromatic418967fa.accept_17_2_1_6_1_3777 53 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 137 278 (accept_3_2 52 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 51 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 137 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 50
  137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 137 278 (accept_3_2 49
  137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 137 278
  (Polychromatic418967fa.accept_7_6_4_5_1_314 48 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 47 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 137 278 (accept_3_2 46 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 137 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 137 278 (Polychromatic418967fa.accept_7_2_4_5_1_313
  44 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 137 278 (accept_3_2 43
  137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 137 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 42 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 137 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 41 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 137 278 (accept_3_2 40 137 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 39 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 137 278
  (Polychromatic418967fa.accept_13_12_7_5_1_3147 38 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 137 278 (accept_3_2 37 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 137 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 36 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 35 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 137 278 (accept_3_2 34 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 137 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 137 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 137 278
  (Polychromatic418967fa.accept_9_5_2_8_1_109 32 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 137 278 (accept_3_2 31 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 137 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 30 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 137 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 29 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 137 278 (accept_3_2 28 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 27 137 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 137 278
  (Polychromatic418967fa.accept_19_7_4_12_1_4769 26 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 137 278 (accept_3_2 25 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 137 278 (Polychromatic418967fa.accept_9_6_2_8_1_592 24 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 23 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 137 278 (accept_3_2 22 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 137 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 137 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 137 278
  (Polychromatic418967fa.accept_7_6_4_5_1_314 20 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 137 278 (accept_3_2 19 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 137 278 (Polychromatic418967fa.accept_16_2_9_6_1_4441 18 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 137 278 (Polychromatic418967fa.accept_21_17_11_5_1_5060 17 137 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 137 278 (accept_3_2 16 137 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 15 137 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 137 278
  (Polychromatic418967fa.accept_9_5_2_8_1_109 14 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 137 278 (accept_3_2 13 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 137 278 (Polychromatic418967fa.accept_9_3_2_8_1_108 12 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 11 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 137 278 (accept_3_2 10 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 137 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 137 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 137 278
  (Polychromatic418967fa.accept_7_1_4_5_1_35 8 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 137 278 (accept_3_2 7 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  137 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 6 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 137 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 5 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 137 278 (accept_3_2 4 137 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 137 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 3 137 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 137 278
  (Polychromatic418967fa.accept_7_2_4_5_1_313 2 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 137 278 (accept_3_2 1 137 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 137
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 136 278 (allA_of_3_0 136 136 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 135 278
  (allA_succ_of_accept 134 135 278 (Polychromatic418967fa.accept_19_1_2_12_1_7725 134 135 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 133 135 278 (accept_3_2 133 135 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 132 135 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 132 135 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 131 135 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 131 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 130 135 278 (accept_3_2 130 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  129 135 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 129 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 128 135 278 (Polychromatic418967fa.accept_17_9_16_6_1_4820 128 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 135 278 (accept_3_2 127 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 126 135 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 126 135
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 135 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 125 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 135 278 (accept_3_2 124 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 135 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 123 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 135 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 122 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 135 278 (accept_3_2 121 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 135 278 (Polychromatic418967fa.accept_19_6_2_12_1_6136 120
  135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 135 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 119 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 135 278 (accept_3_2 118 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 135 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 117 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 135 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 116 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 135 278 (accept_3_2 115 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 135 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 114 135
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 135 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 113 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 135 278 (accept_3_2 112 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 135 278 (Polychromatic418967fa.accept_16_15_7_6_1_1453 111 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 110 135 278 (Polychromatic418967fa.accept_20_10_15_18_1_7100 110 135 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 135 278 (accept_3_2 109 135 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 135 278 (Polychromatic418967fa.accept_7_3_2_5_1_147
  108 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 135 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 107 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 135 278 (accept_3_2 106 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 135 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 105 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 135 278 (Polychromatic418967fa.accept_19_9_2_12_1_6243 104 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 135 278 (accept_3_2 103 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 135 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 102 135
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 135 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 101 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 135 278 (accept_3_2 100 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 135 278 (Polychromatic418967fa.accept_19_4_2_12_1_10527 99 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 135 278 (Polychromatic418967fa.accept_19_3_2_12_1_13118 98 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 135 278 (accept_3_2 97 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 135 278 (Polychromatic418967fa.accept_18_6_9_8_1_6812 96 135
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 135 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 95 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 135 278 (accept_3_2 94 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 135 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 93 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 135 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 92 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 135 278 (accept_3_2 91 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 135 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 90 135
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 135 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 89 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 135 278 (accept_3_2 88 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 135 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 87 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 135 278 (Polychromatic418967fa.accept_19_10_2_12_1_6242 86 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 135 278 (accept_3_2 85 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 135 278 (Polychromatic418967fa.accept_25_9_10_3_1_1406 84 135
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 135 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 83 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 135 278 (accept_3_2 82 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 135 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 81 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 135 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 80 135 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 135 278 (accept_3_2 79 135 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 135 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 78 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 135 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 77 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 135 278 (accept_3_2 76 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 135 278 (Polychromatic418967fa.accept_17_7_16_6_1_3705 75 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 135 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 74 135 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 135 278 (accept_3_2 73 135 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 135 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 72 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 135 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 71 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 135 278 (accept_3_2 70 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 135 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 69 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 135 278 (Polychromatic418967fa.accept_22_2_3_14_1_9314 68 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 135 278 (accept_3_2 67 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 135 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 66 135 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 135 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 65 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 135 278 (accept_3_2 64 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 135 278 (Polychromatic418967fa.accept_10_3_5_8_1_1132 63 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 135 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 62 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 135 278 (accept_3_2 61 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 135 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 60 135 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 135 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 59 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 135 278 (accept_3_2 58 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 135 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 57 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 135 278 (Polychromatic418967fa.accept_20_16_15_18_1_5605 56 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 135 278 (accept_3_2 55 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 135 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 54 135
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 135 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 53 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 135 278 (accept_3_2 52 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 135 278 (Polychromatic418967fa.accept_23_5_20_2_1_5569 51 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 135 278 (Polychromatic418967fa.accept_20_10_15_18_1_7100 50 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 135 278 (accept_3_2 49 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 135 278 (Polychromatic418967fa.accept_19_10_2_12_1_6242 48 135
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 135 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 47 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 135 278 (accept_3_2 46 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 135 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 45 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 135 278 (Polychromatic418967fa.accept_17_10_16_6_1_4890 44 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 135 278 (accept_3_2 43 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 135 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 42 135
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 135 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 41 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 135 278 (accept_3_2 40 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 135 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 39 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 135 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 38 135 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 135 278 (accept_3_2 37 135 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 135 278 (Polychromatic418967fa.accept_19_17_2_12_1_4751 36 135 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 135 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 35 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 135 278 (accept_3_2 34 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 135 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 33 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 135 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 32 135 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 135 278 (accept_3_2 31 135 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 135 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 30 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 135 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 29 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 135 278 (accept_3_2 28 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 135 278 (Polychromatic418967fa.accept_10_7_5_8_1_1167 27 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 135 278 (Polychromatic418967fa.accept_17_9_16_6_1_4820 26 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 135 278 (accept_3_2 25 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 135 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 24 135 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 135 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 23 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 135 278 (accept_3_2 22 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 135 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 21 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 135 278 (Polychromatic418967fa.accept_19_1_2_12_1_7725 20 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 135 278 (accept_3_2 19 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 135 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 18 135 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 135 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 17 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 135 278 (accept_3_2 16 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 135 278 (Polychromatic418967fa.accept_16_15_7_6_1_1453 15 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 135 278 (Polychromatic418967fa.accept_19_14_2_12_1_13164 14 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 135 278 (accept_3_2 13 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 135 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 12 135
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 135 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 11 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 135 278 (accept_3_2 10 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  135 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 9 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 135 278 (Polychromatic418967fa.accept_47_8_41_43_1_17056 8 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 135 278 (accept_3_2 7 135 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 135 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 6 135 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 135 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 5 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 135 278 (accept_3_2 4 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  135 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 3 135 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 135 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 2 135 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 135 278 (accept_3_2 1 135 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 135
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 134 278 (allA_succ_of_accept 133 134 278 (accept_3_2 133 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 132 134 278 2 66 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 131 134 278 (Polychromatic418967fa.accept_13_1_4_5_1_113 131 134 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 130 134 278 2 65 67 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 129 134 278
  (Polychromatic418967fa.accept_7_3_1_5_1_44 129 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 128 134 278 2 64 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 127 134 278 (accept_3_2 127 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 126 134 278 2 63 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 125 134 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 125 134 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 124 134 278 2 62 67 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 123 134 278
  (Polychromatic418967fa.accept_7_4_1_5_1_540 123 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 122 134 278 2 61 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 121 134 278 (accept_3_2 121 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 120 134 278 2 60 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 119 134 278 (Polychromatic418967fa.accept_10_9_4_8_1_741 119 134 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 118 134 278 2 59 67 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 117 134 278
  (Polychromatic418967fa.accept_21_12_8_5_1_5041 117 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 116 134 278 2 58 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 115 134 278 (accept_3_2 115 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 134 278 2 57 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 134 278 (Polychromatic418967fa.accept_13_9_4_5_1_1651 113 134 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 134 278 2 56 67 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 111 134 278
  (Polychromatic418967fa.accept_7_6_1_5_1_322 111 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 110 134 278 2 55 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 109 134 278 (accept_3_2 109 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 134 278 2 54 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 134 278 (Polychromatic418967fa.accept_21_2_8_5_1_5057 107 134 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 134 278 2 53 67 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 134 278
  (Polychromatic418967fa.accept_13_1_4_5_1_113 105 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 134 278 2 52 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 134 278 (accept_3_2 103 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 134 278 2 51 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 134 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 101 134 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 134 278 2 50 67 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 134 278
  (Polychromatic418967fa.accept_10_9_4_8_1_741 99 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 134 278 2 49 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 134 278 (accept_3_2 97 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 134 278 2 48 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 134 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 95 134 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 134 278 2 47 67 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 134 278
  (Polychromatic418967fa.accept_13_2_4_5_1_3152 93 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 134 278 2 46 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 134 278 (accept_3_2 91 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 134 278 2 45 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 134 278 (Polychromatic418967fa.accept_10_9_4_8_1_741 89 134 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 134 278 2 44 67 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 134 278
  (Polychromatic418967fa.accept_7_3_1_5_1_44 87 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 134 278 2 43 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 134 278 (accept_3_2 85 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 134 278 2 42 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 134 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 83 134 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 134 278 2 41 67 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 134 278
  (Polychromatic418967fa.accept_7_4_1_5_1_540 81 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 134 278 2 40 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 134 278 (accept_3_2 79 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 134 278 2 39 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 134 278 (Polychromatic418967fa.accept_13_12_4_5_1_1637 77 134 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 134 278 2 38 67 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 134 278
  (Polychromatic418967fa.accept_13_10_4_5_1_2331 75 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 134 278 2 37 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 134 278 (accept_3_2 73 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 134 278 2 36 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 134 278 (Polychromatic418967fa.accept_13_6_4_5_1_2330 71 134 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 134 278 2 35 67 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 134 278
  (Polychromatic418967fa.accept_7_6_1_5_1_322 69 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 134 278 2 34 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 134 278 (accept_3_2 67 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 134 278 2 33 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 134 278 (Polychromatic418967fa.accept_15_5_14_8_1_1376 65 134 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 134 278 2 32 67 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 134 278
  (Polychromatic418967fa.accept_22_19_2_14_1_9368 63 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 62 134 278 2 31 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 61 134 278 (accept_3_2 61 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 134 278 2 30 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 134 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 59 134 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 134 278 2 29 67 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 134 278
  (Polychromatic418967fa.accept_21_15_8_5_1_12668 57 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 56 134 278 2 28 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 55 134 278 (accept_3_2 55 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 134 278 2 27 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 134 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 53 134 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 134 278 2 26 67 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 134 278
  (Polychromatic418967fa.accept_13_12_4_5_1_1637 51 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 134 278 2 25 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 134 278 (accept_3_2 49 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 134 278 2 24 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 134 278 (Polychromatic418967fa.accept_19_9_1_12_1_6234 47 134 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 134 278 2 23 67 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 134 278
  (Polychromatic418967fa.accept_7_3_1_5_1_44 45 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 134 278 2 22 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 134 278 (accept_3_2 43 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 134 278 2 21 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 134 278 (Polychromatic418967fa.accept_7_6_1_5_1_322 41 134 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 134 278 2 20 67 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 134 278
  (Polychromatic418967fa.accept_7_4_1_5_1_540 39 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 134 278 2 19 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 134 278 (accept_3_2 37 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 134 278 2 18 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 134 278 (Polychromatic418967fa.accept_13_9_4_5_1_1651 35 134 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 134 278 2 17 67 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 134 278
  (Polychromatic418967fa.accept_21_12_8_5_1_5041 33 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 134 278 2 16 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 134 278 (accept_3_2 31 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 134 278 2 15 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 134 278 (Polychromatic418967fa.accept_10_9_4_8_1_741 29 134 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 134 278 2 14 67 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 134 278
  (Polychromatic418967fa.accept_7_6_1_5_1_322 27 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 134 278 2 13 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 134 278 (accept_3_2 25 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 134 278 2 12 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 134 278 (Polychromatic418967fa.accept_11_1_2_3_1_688 23 134 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 134 278 2 11 67 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 134 278
  (Polychromatic418967fa.accept_15_6_14_8_1_245 21 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 134 278 2 10 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 134 278 (accept_3_2 19 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 134 278 2 9 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 134 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 17 134 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 134 278 2 8 67 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 134 278
  (Polychromatic418967fa.accept_13_2_4_5_1_3152 15 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 134 278 2 7 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 134 278 (accept_3_2 13 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 134 278 2 6 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 134 278 (Polychromatic418967fa.accept_7_4_1_5_1_540 11 134 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 134 278 2 5 67 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 134 278
  (Polychromatic418967fa.accept_10_9_4_8_1_741 9 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 134 278 2 4 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 134 278 (accept_3_2 7 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 134
  278 2 3 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  134 278 (Polychromatic418967fa.accept_15_5_14_8_1_1376 5 134 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 134 278 2 2 67 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 134 278 (Polychromatic418967fa.accept_7_3_1_5_1_44 3 134 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 134 278 2 1 67 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 134 278 (accept_3_2 1 134 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 134
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 133 278 (allA_of_3_0 133 133 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 132 278
  (allA_succ_of_accept 131 132 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 131 132 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 130 132 278 2 65 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 129 132 278 (Polychromatic418967fa.accept_9_3_6_8_1_308
  129 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 128 132 278 2 64 66 139
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 127 132 278
  (accept_3_2 127 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 126 132 278 2 63 66 139 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 125 132 278
  (Polychromatic418967fa.accept_10_5_2_8_1_135 125 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 124 132 278 2 62 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 123 132 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 123 132 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 122 132 278 2 61 66 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 121 132 278 (accept_3_2 121 132 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 120 132 278 2 60 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 119 132 278
  (Polychromatic418967fa.accept_9_2_6_8_1_321 119 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 118 132 278 2 59 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 117 132 278 (Polychromatic418967fa.accept_16_5_4_6_1_3349 117 132 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 116 132 278 2 58 66 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 115 132 278 (accept_3_2 115 132 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 114 132 278 2 57 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 113 132 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 113 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 112 132 278 2 56 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 111 132 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 111 132 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 132 278 2 55 66 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 132 278 (accept_3_2 109 132 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 108 132 278 2 54 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 107 132 278
  (Polychromatic418967fa.accept_13_3_2_5_1_1632 107 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 106 132 278 2 53 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 105 132 278 (Polychromatic418967fa.accept_10_5_2_8_1_135 105 132 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 104 132 278 2 52 66 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 103 132 278 (accept_3_2 103 132 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 102 132 278 2 51 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 101 132 278
  (Polychromatic418967fa.accept_9_2_6_8_1_321 101 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 100 132 278 2 50 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 99 132 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 99 132 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 98 132 278 2 49 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 97 132 278 (accept_3_2 97 132 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 96 132 278 2 48 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 95 132 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 95
  132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 132 278 2 47 66 139 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 132 278
  (Polychromatic418967fa.accept_9_3_6_8_1_308 93 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 132 278 2 46 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 132 278 (accept_3_2 91 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 132 278 2 45 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 132 278 (Polychromatic418967fa.accept_19_13_18_12_1_3428 89 132 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 132 278 2 44 66 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 132 278
  (Polychromatic418967fa.accept_13_9_2_5_1_2310 87 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 132 278 2 43 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 132 278 (accept_3_2 85 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 132 278 2 42 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 132 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 83 132 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 132 278 2 41 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 132 278
  (Polychromatic418967fa.accept_7_4_6_5_1_141 81 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 132 278 2 40 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 132 278 (accept_3_2 79 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 132 278 2 39 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 132 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 77 132 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 132 278 2 38 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 132 278
  (Polychromatic418967fa.accept_9_3_6_8_1_308 75 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 132 278 2 37 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 132 278 (accept_3_2 73 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 132 278 2 36 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 132 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 71 132 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 132 278 2 35 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 132 278
  (Polychromatic418967fa.accept_13_4_2_5_1_4045 69 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 132 278 2 34 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 132 278 (accept_3_2 67 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 132 278 2 33 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 132 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 65 132 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 132 278 2 32 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 132 278
  (Polychromatic418967fa.accept_15_3_12_8_1_738 63 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 132 278 2 31 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 132 278 (accept_3_2 61 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 132 278 2 30 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 132 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 59 132 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 132 278 2 29 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 132 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 57 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 132 278 2 28 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 132 278 (accept_3_2 55 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 132 278 2 27 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 132 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 53 132 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 132 278 2 26 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 132 278
  (Polychromatic418967fa.accept_13_12_2_5_1_1634 51 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 132 278 2 25 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 132 278 (accept_3_2 49 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 132 278 2 24 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 132 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 47 132 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 132 278 2 23 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 132 278
  (Polychromatic418967fa.accept_10_5_2_8_1_135 45 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 132 278 2 22 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 132 278 (accept_3_2 43 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 132 278 2 21 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 132 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 41 132 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 132 278 2 20 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 132 278
  (Polychromatic418967fa.accept_7_4_6_5_1_141 39 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 132 278 2 19 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 132 278 (accept_3_2 37 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 132 278 2 18 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 132 278 (Polychromatic418967fa.accept_10_5_2_8_1_135 35 132 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 132 278 2 17 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 132 278
  (Polychromatic418967fa.accept_13_7_2_5_1_2344 33 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 132 278 2 16 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 132 278 (accept_3_2 31 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 132 278 2 15 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 132 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 29 132 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 132 278 2 14 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 132 278
  (Polychromatic418967fa.accept_14_13_6_12_1_3126 27 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 26 132 278 2 13 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 25 132 278 (accept_3_2 25 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 132 278 2 12 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 132 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 23 132 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 132 278 2 11 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 132 278
  (Polychromatic418967fa.accept_9_3_6_8_1_308 21 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 132 278 2 10 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 132 278 (accept_3_2 19 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 132 278 2 9 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 132 278 (Polychromatic418967fa.accept_13_4_2_5_1_4045 17 132 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 132 278 2 8 66 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 132 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 15 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 132 278 2 7 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 132 278 (accept_3_2 13 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 132 278 2 6 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 132 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 11 132 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 132 278 2 5 66 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 132 278
  (Polychromatic418967fa.accept_13_9_2_5_1_2310 9 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 132 278 2 4 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 132 278 (accept_3_2 7 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 132
  278 2 3 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  132 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 5 132 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 132 278 2 2 66 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 132 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 3 132 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 132 278 2 1 66 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 132 278 (accept_3_2 1 132 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 132
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 131 278 (allA_succ_of_accept 130 131 278 (accept_3_2 130 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 129 131 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 129 131 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 128 131 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 128 131
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 131 278 (accept_3_2 127 131
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 126 131 278
  (Polychromatic418967fa.accept_13_9_1_5_1_964 126 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 125 131 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 125 131 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 131 278 (accept_3_2 124 131 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 123 131 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 123 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 131 278
  (Polychromatic418967fa.accept_14_10_5_12_1_3995 122 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 121 131 278 (accept_3_2 121 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 120 131 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 120 131 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 131 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 119 131
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 131 278 (accept_3_2 118 131
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 131 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 117 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 116 131 278 (Polychromatic418967fa.accept_12_8_11_2_1_1277 116 131 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 131 278 (accept_3_2 115 131 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 114 131 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 114 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 131 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 113 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 131 278 (accept_3_2 112 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 131 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 111 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 131 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 110 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 131 278 (accept_3_2 109 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 131 278 (Polychromatic418967fa.accept_13_4_1_5_1_1628 108 131
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 131 278
  (Polychromatic418967fa.accept_13_3_1_5_1_499 107 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 131 278 (accept_3_2 106 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 131 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 105 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 131 278 (Polychromatic418967fa.accept_12_8_11_2_1_1277 104 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 131 278 (accept_3_2 103 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 131 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 102 131
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 131 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 101 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 131 278 (accept_3_2 100 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 131 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 99 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 131 278 (Polychromatic418967fa.accept_16_2_3_6_1_3372 98 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 131 278 (accept_3_2 97 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 131 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 96 131 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 131 278
  (Polychromatic418967fa.accept_11_7_10_3_1_633 95 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 131 278 (accept_3_2 94 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 131 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 93 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 131 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 92 131 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 131 278 (accept_3_2 91 131 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 131 278 (Polychromatic418967fa.accept_13_12_1_5_1_1650 90 131 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 131 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 89 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 131 278 (accept_3_2 88 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 131 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 87 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 131 278 (Polychromatic418967fa.accept_13_8_1_5_1_3176 86 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 131 278 (accept_3_2 85 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 131 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 84 131 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 131 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 83 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 131 278 (accept_3_2 82 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 131 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 81 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 131 278 (Polychromatic418967fa.accept_12_8_11_2_1_1277 80 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 131 278 (accept_3_2 79 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 131 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 78 131 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 131 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 77 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 131 278 (accept_3_2 76 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 131 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 75 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 131 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 74 131 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 131 278 (accept_3_2 73 131 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 131 278 (Polychromatic418967fa.accept_15_12_11_8_1_1392 72 131 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 131 278
  (Polychromatic418967fa.accept_13_6_1_5_1_3988 71 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 131 278 (accept_3_2 70 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 131 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 69 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 131 278 (Polychromatic418967fa.accept_12_8_11_2_1_1277 68 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 131 278 (accept_3_2 67 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 131 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 66 131 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 131 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 65 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 131 278 (accept_3_2 64 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 131 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 63 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 131 278 (Polychromatic418967fa.accept_11_7_10_3_1_633 62 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 131 278 (accept_3_2 61 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 131 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 60 131 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 131 278
  (Polychromatic418967fa.accept_10_9_1_8_1_755 59 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 131 278 (accept_3_2 58 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 131 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 57 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 131 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 56 131 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 131 278 (accept_3_2 55 131 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 131 278 (Polychromatic418967fa.accept_22_10_21_14_1_9394 54 131 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 131 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 53 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 131 278 (accept_3_2 52 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 131 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 51 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 131 278 (Polychromatic418967fa.accept_15_5_11_8_1_1391 50 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 131 278 (accept_3_2 49 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 131 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 48 131 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 131 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 47 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 131 278 (accept_3_2 46 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 131 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 45 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 131 278 (Polychromatic418967fa.accept_12_8_11_2_1_1277 44 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 131 278 (accept_3_2 43 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 131 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 42 131 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 131 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 41 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 131 278 (accept_3_2 40 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 131 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 39 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 131 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 38 131 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 131 278 (accept_3_2 37 131 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 131 278 (Polychromatic418967fa.accept_16_4_3_6_1_6805 36 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 131 278
  (Polychromatic418967fa.accept_13_9_1_5_1_964 35 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 131 278 (accept_3_2 34 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 131 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 33 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 131 278 (Polychromatic418967fa.accept_12_8_11_2_1_1277 32 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 131 278 (accept_3_2 31 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 131 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 30 131 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 131 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 29 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 131 278 (accept_3_2 28 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 131 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 27 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 131 278 (Polychromatic418967fa.accept_22_4_21_14_1_9361 26 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 131 278 (accept_3_2 25 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 131 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 24 131 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 131 278
  (Polychromatic418967fa.accept_10_3_1_8_1_132 23 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 131 278 (accept_3_2 22 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 131 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 21 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 131 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 20 131 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 131 278 (accept_3_2 19 131 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 131 278 (Polychromatic418967fa.accept_11_7_10_3_1_633 18 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 131 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 17 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 131 278 (accept_3_2 16 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 131 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 15 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 131 278 (Polychromatic418967fa.accept_18_14_5_8_1_1880 14 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 131 278 (accept_3_2 13 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 131 278 (Polychromatic418967fa.accept_9_3_5_8_1_99 12 131 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 131 278
  (Polychromatic418967fa.accept_9_2_5_8_1_11 11 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 131 278 (accept_3_2 10 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  131 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 9 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 131 278 (Polychromatic418967fa.accept_12_8_11_2_1_1277 8 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 131 278 (accept_3_2 7 131 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 131 278 (Polychromatic418967fa.accept_9_6_5_8_1_598 6 131 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 131 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 5 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 131 278 (accept_3_2 4 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  131 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 3 131 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 131 278 (Polychromatic418967fa.accept_9_2_5_8_1_11 2 131 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 131 278 (accept_3_2 1 131 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 131
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 130 278 (allA_of_3_0 130 130 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 129 278
  (allA_succ_of_accept 128 129 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 128 129 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 129 278 (accept_3_2 127 129 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 126 129 278 (Polychromatic418967fa.accept_11_5_8_3_1_66 126 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 129 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 125 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 129 278 (accept_3_2 124 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 129 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 123 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 129 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 122 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 129 278 (accept_3_2 121 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 129 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 120 129
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 129 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 119 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 129 278 (accept_3_2 118 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 129 278 (Polychromatic418967fa.accept_10_7_9_8_1_1135 117 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 129 278 (Polychromatic418967fa.accept_11_6_8_3_1_2236 116 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 129 278 (accept_3_2 115 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 129 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 114 129
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 129 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 113 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 129 278 (accept_3_2 112 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 129 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 111 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 129 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 110 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 129 278 (accept_3_2 109 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 129 278 (Polychromatic418967fa.accept_13_4_12_5_1_476 108 129
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 129 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 107 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 129 278 (accept_3_2 106 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 129 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 105 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 129 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 104 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 129 278 (accept_3_2 103 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 129 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 102 129
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 129 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 101 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 129 278 (accept_3_2 100 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 129 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 99 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 129 278 (Polychromatic418967fa.accept_13_7_12_5_1_1603 98 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 129 278 (accept_3_2 97 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 129 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 96 129 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 129 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 95 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 129 278 (accept_3_2 94 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 129 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 93 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 129 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 92 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 129 278 (accept_3_2 91 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 129 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 90 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 129 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 89 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 129 278 (accept_3_2 88 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 129 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 87 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 129 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 86 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 129 278 (accept_3_2 85 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 129 278 (Polychromatic418967fa.accept_10_4_9_8_1_125 84 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 129 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 83 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 129 278 (accept_3_2 82 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 129 278 (Polychromatic418967fa.accept_10_1_9_8_1_123 81 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 129 278 (Polychromatic418967fa.accept_13_2_12_5_1_1602 80 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 129 278 (accept_3_2 79 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 129 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 78 129 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 129 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 77 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 129 278 (accept_3_2 76 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 129 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 75 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 129 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 74 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 129 278 (accept_3_2 73 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 129 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 72 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 129 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 71 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 129 278 (accept_3_2 70 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 129 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 69 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 129 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 68 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 129 278 (accept_3_2 67 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 129 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 66 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 129 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 65 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 129 278 (accept_3_2 64 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 129 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 63 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 129 278 (Polychromatic418967fa.accept_15_2_9_8_1_736 62 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 129 278 (accept_3_2 61 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 129 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 60 129 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 129 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 59 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 129 278 (accept_3_2 58 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 129 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 57 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 129 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 56 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 129 278 (accept_3_2 55 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 129 278 (Polychromatic418967fa.accept_10_4_9_8_1_125 54 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 129 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 53 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 129 278 (accept_3_2 52 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 129 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 51 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 129 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 50 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 129 278 (accept_3_2 49 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 129 278 (Polychromatic418967fa.accept_15_3_9_8_1_3164 48 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 129 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 47 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 129 278 (accept_3_2 46 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 129 278 (Polychromatic418967fa.accept_13_6_12_5_1_2304 45 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 129 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 44 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 129 278 (accept_3_2 43 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 129 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 42 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 129 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 41 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 129 278 (accept_3_2 40 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 129 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 39 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 129 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 38 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 129 278 (accept_3_2 37 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 129 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 36 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 129 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 35 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 129 278 (accept_3_2 34 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 129 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 33 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 129 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 32 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 129 278 (accept_3_2 31 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 129 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 30 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 129 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 29 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 129 278 (accept_3_2 28 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 129 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 27 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 129 278 (Polychromatic418967fa.accept_19_7_15_12_1_4800 26 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 129 278 (accept_3_2 25 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 129 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 24 129 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 129 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 23 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 129 278 (accept_3_2 22 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 129 278 (Polychromatic418967fa.accept_10_1_9_8_1_123 21 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 129 278 (Polychromatic418967fa.accept_9_2_3_8_1_318 20 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 129 278 (accept_3_2 19 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 129 278 (Polychromatic418967fa.accept_12_6_9_2_1_311 18 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 129 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 17 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 129 278 (accept_3_2 16 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 129 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 15 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 129 278 (Polychromatic418967fa.accept_9_5_3_8_1_316 14 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 129 278 (accept_3_2 13 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 129 278 (Polychromatic418967fa.accept_17_12_10_6_1_3691 12 129 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 129 278
  (Polychromatic418967fa.accept_4_3_1_2_1_62 11 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 129 278 (accept_3_2 10 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  129 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 9 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 129 278 (Polychromatic418967fa.accept_7_1_3_5_1_33 8 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 129 278 (accept_3_2 7 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 129 278 (Polychromatic418967fa.accept_9_6_3_8_1_595 6 129 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 129 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 5 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 129 278 (accept_3_2 4 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  129 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 3 129 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 129 278 (Polychromatic418967fa.accept_7_2_3_5_1_34 2 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 129 278 (accept_3_2 1 129 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 129
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 128 278 (allA_succ_of_accept 127 128 278 (accept_3_2 127 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 126 128 278 2 63 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 125 128 278 (Polychromatic418967fa.accept_11_4_7_3_1_289 125 128 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 124 128 278 2 62 64 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 123 128 278
  (Polychromatic418967fa.accept_7_4_2_5_1_527 123 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 122 128 278 2 61 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 121 128 278 (accept_3_2 121 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 120 128 278 2 60 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 119 128 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 119 128 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 118 128 278 2 59 64 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 117 128 278
  (Polychromatic418967fa.accept_17_15_9_6_1_8705 117 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 116 128 278 2 58 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 115 128 278 (accept_3_2 115 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 128 278 2 57 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 128 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 113 128 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 128 278 2 56 64 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 111 128 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 111 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 110 128 278 2 55 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 109 128 278 (accept_3_2 109 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 128 278 2 54 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 128 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 107 128 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 128 278 2 53 64 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 128 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 105 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 128 278 2 52 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 128 278 (accept_3_2 103 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 128 278 2 51 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 128 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 101 128 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 128 278 2 50 64 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 128 278
  (Polychromatic418967fa.accept_27_18_20_8_1_17055 99 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 98 128 278 2 49 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 97 128 278 (accept_3_2 97 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 128 278 2 48 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 128 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 95 128 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 128 278 2 47 64 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 128 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 93 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 128 278 2 46 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 128 278 (accept_3_2 91 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 128 278 2 45 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 128 278 (Polychromatic418967fa.accept_12_5_8_2_1_309 89 128 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 128 278 2 44 64 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 128 278
  (Polychromatic418967fa.accept_7_3_2_5_1_147 87 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 128 278 2 43 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 128 278 (accept_3_2 85 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 128 278 2 42 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 128 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 83 128 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 128 278 2 41 64 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 128 278
  (Polychromatic418967fa.accept_7_4_2_5_1_527 81 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 128 278 2 40 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 128 278 (accept_3_2 79 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 128 278 2 39 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 128 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 77 128 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 128 278 2 38 64 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 128 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 75 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 128 278 2 37 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 128 278 (accept_3_2 73 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 128 278 2 36 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 128 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 71 128 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 128 278 2 35 64 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 128 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 69 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 128 278 2 34 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 128 278 (accept_3_2 67 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 128 278 2 33 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 128 278 (Polychromatic418967fa.accept_11_10_7_3_1_3679 65 128 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 128 278 2 32 64 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 128 278
  (Polychromatic418967fa.accept_14_7_2_12_1_1430 63 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 128 278 2 31 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 128 278 (accept_3_2 61 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 128 278 2 30 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 128 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 59 128 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 128 278 2 29 64 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 128 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 57 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 128 278 2 28 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 128 278 (accept_3_2 55 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 128 278 2 27 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 128 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 53 128 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 128 278 2 26 64 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 128 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 51 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 128 278 2 25 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 128 278 (accept_3_2 49 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 128 278 2 24 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 128 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 47 128 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 128 278 2 23 64 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 128 278
  (Polychromatic418967fa.accept_7_3_2_5_1_147 45 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 128 278 2 22 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 128 278 (accept_3_2 43 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 128 278 2 21 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 128 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 41 128 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 128 278 2 20 64 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 128 278
  (Polychromatic418967fa.accept_7_4_2_5_1_527 39 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 128 278 2 19 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 128 278 (accept_3_2 37 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 128 278 2 18 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 128 278 (Polychromatic418967fa.accept_12_11_8_2_1_1274 35 128 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 128 278 2 17 64 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 128 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 33 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 128 278 2 16 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 128 278 (accept_3_2 31 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 128 278 2 15 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 128 278 (Polychromatic418967fa.accept_12_5_8_2_1_309 29 128 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 128 278 2 14 64 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 128 278
  (Polychromatic418967fa.accept_23_4_13_2_1_17054 27 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 26 128 278 2 13 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 25 128 278 (accept_3_2 25 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 128 278 2 12 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 128 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 23 128 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 128 278 2 11 64 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 128 278
  (Polychromatic418967fa.accept_9_3_2_8_1_108 21 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 128 278 2 10 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 128 278 (accept_3_2 19 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 128 278 2 9 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 128 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 17 128 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 128 278 2 8 64 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 128 278
  (Polychromatic418967fa.accept_9_6_2_8_1_592 15 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 128 278 2 7 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 128 278 (accept_3_2 13 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 128 278 2 6 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 128 278 (Polychromatic418967fa.accept_7_4_2_5_1_527 11 128 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 128 278 2 5 64 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 128 278
  (Polychromatic418967fa.accept_19_9_14_12_1_7764 9 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 128 278 2 4 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 128 278 (accept_3_2 7 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 128
  278 2 3 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  128 278 (Polychromatic418967fa.accept_9_5_2_8_1_109 5 128 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 128 278 2 2 64 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 128 278 (Polychromatic418967fa.accept_7_3_2_5_1_147 3 128 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 128 278 2 1 64 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 128 278 (accept_3_2 1 128 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 128
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 127 278 (allA_of_3_0 127 127 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 126 278
  (allA_succ_of_accept 125 126 278 (Polychromatic418967fa.accept_24_5_6_14_1_10448 125 126 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 124 126 278 2 62 63 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 123 126 278
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 123 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 122 126 278 2 61 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 121 126 278 (accept_3_2 121 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 120 126 278 2 60 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 119 126 278 (Polychromatic418967fa.accept_13_2_9_5_1_959 119 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 118 126 278 2 59 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 117 126 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 117 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 116 126 278 2 58 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 115 126 278 (accept_3_2 115 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 114 126 278 2 57 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 113 126 278 (Polychromatic418967fa.accept_10_3_6_8_1_1169 113 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 112 126 278 2 56 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 111 126 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 111 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 110 126 278 2 55 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 109 126 278 (accept_3_2 109 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 108 126 278 2 54 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 107 126 278 (Polychromatic418967fa.accept_11_8_5_3_1_694 107 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 106 126 278 2 53 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 105 126 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 105 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 104 126 278 2 52 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 103 126 278 (accept_3_2 103 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 102 126 278 2 51 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 101 126 278 (Polychromatic418967fa.accept_17_16_7_6_1_7343 101 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 100 126 278 2 50 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 99 126 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 99 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 98 126 278 2 49 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 97 126 278 (accept_3_2 97 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 96 126 278 2 48 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 95 126 278 (Polychromatic418967fa.accept_13_4_9_5_1_1641 95 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 94 126 278 2 47 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 93 126 278
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 93 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 92 126 278 2 46 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 91 126 278 (accept_3_2 91 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 90 126 278 2 45 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 89 126 278 (Polychromatic418967fa.accept_15_14_6_8_1_1410 89 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88 126 278 2 44 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 126 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 87 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 86 126 278 2 43 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 85 126 278 (accept_3_2 85 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 84 126 278 2 42 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 83 126 278 (Polychromatic418967fa.accept_10_3_6_8_1_1169 83 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 82 126 278 2 41 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 81 126 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 81 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 80 126 278 2 40 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 79 126 278 (accept_3_2 79 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 78 126 278 2 39 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 77 126 278 (Polychromatic418967fa.accept_15_2_6_8_1_754 77 126 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 76 126 278 2 38 63 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 75 126 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 75 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 74 126 278 2 37 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 73 126 278 (accept_3_2 73 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 72 126 278 2 36 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 71 126 278 (Polychromatic418967fa.accept_22_5_16_14_1_9386 71 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 70 126 278 2 35 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 69 126 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 69 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 68 126 278 2 34 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 67 126 278 (accept_3_2 67 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 126 278 2 33 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 126 278 (Polychromatic418967fa.accept_17_14_7_6_1_11222 65 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 64 126 278 2 32 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 63 126 278
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 63 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 62 126 278 2 31 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 61 126 278 (accept_3_2 61 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 60 126 278 2 30 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 59 126 278 (Polychromatic418967fa.accept_15_14_6_8_1_1410 59 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 58 126 278 2 29 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 57 126 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 57 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 56 126 278 2 28 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 55 126 278 (accept_3_2 55 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 54 126 278 2 27 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 53 126 278 (Polychromatic418967fa.accept_10_3_6_8_1_1169 53 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 52 126 278 2 26 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 51 126 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 51 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 50 126 278 2 25 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 49 126 278 (accept_3_2 49 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 48 126 278 2 24 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 47 126 278 (Polychromatic418967fa.accept_15_2_6_8_1_754 47 126 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 126 278 2 23 63 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 126 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 45 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 126 278 2 22 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 126 278 (accept_3_2 43 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 42 126 278 2 21 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 41 126 278 (Polychromatic418967fa.accept_11_8_5_3_1_694 41 126 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 40 126 278 2 20 63 139 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 39 126 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 39 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 38 126 278 2 19 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 37 126 278 (accept_3_2 37 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 36 126 278 2 18 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 35 126 278 (Polychromatic418967fa.accept_22_13_16_14_1_11030 35 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 34 126 278 2 17 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 33 126 278
  (Polychromatic418967fa.accept_10_3_6_8_1_1169 33 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 32 126 278 2 16 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 31 126 278 (accept_3_2 31 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 30 126 278 2 15 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 29 126 278 (Polychromatic418967fa.accept_13_3_9_5_1_2340 29 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 28 126 278 2 14 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 27 126 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 27 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 26 126 278 2 13 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 25 126 278 (accept_3_2 25 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 24 126 278 2 12 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 23 126 278 (Polychromatic418967fa.accept_10_3_6_8_1_1169 23 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 126 278 2 11 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 126 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 21 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 20 126 278 2 10 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 19 126 278 (accept_3_2 19 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 18 126 278 2 9 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 17 126 278 (Polychromatic418967fa.accept_13_4_9_5_1_1641 17 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 16 126 278 2 8 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 15 126 278
  (Polychromatic418967fa.accept_12_3_6_2_1_747 15 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 14 126 278 2 7 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 13 126 278 (accept_3_2 13 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 12 126 278 2 6 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 11 126 278 (Polychromatic418967fa.accept_25_11_1_3_1_17053 11 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 10 126 278 2 5 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 9 126 278
  (Polychromatic418967fa.accept_12_9_6_2_1_1273 9 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 8 126 278 2 4 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 7 126 278 (accept_3_2 7 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 6 126
  278 2 3 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 5
  126 278 (Polychromatic418967fa.accept_22_5_16_14_1_9386 5 126 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 4 126 278 2 2 63 139 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 3 126 278 (Polychromatic418967fa.accept_10_3_6_8_1_1169 3 126 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 2 126 278 2 1 63 139 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 1 126 278 (accept_3_2 1 126 278
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 126
  278))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 125 278 (allA_succ_of_accept 124 125 278 (accept_3_2 124 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 123 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 123 125 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 125 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 122 125
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 125 278 (accept_3_2 121 125
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 125 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 120 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 119 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 119 125 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 125 278 (accept_3_2 118 125 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 117 125 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 117 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 125 278
  (Polychromatic418967fa.accept_7_4_6_5_1_141 116 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 125 278 (accept_3_2 115 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 125 278 (Polychromatic418967fa.accept_13_10_8_5_1_1616 114 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 113 125 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 113 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 125 278 (accept_3_2 112 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 111 125
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 125 278
  (Polychromatic418967fa.accept_18_2_17_8_1_1893 110 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 125 278 (accept_3_2 109 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 108 125 278 (Polychromatic418967fa.accept_15_3_5_8_1_1387 108 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62
  107 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 125 278 (accept_3_2
  106 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 125 278
  (Polychromatic418967fa.accept_6_3_5_2_1_12 105 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 125 278 (Polychromatic418967fa.accept_12_8_5_2_1_746 104 125 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 125 278 (accept_3_2 103 125 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 125 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 102 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 125 278
  (Polychromatic418967fa.accept_13_10_8_5_1_1616 101 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 125 278 (accept_3_2 100 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 99 125 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 125 278 (Polychromatic418967fa.accept_19_3_11_12_1_9102 98 125
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 125 278 (accept_3_2 97 125
  278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 125 278
  (Polychromatic418967fa.accept_19_1_11_12_1_6112 96 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 95 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 125 278 (accept_3_2 94 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 125 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 93 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 125 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 92 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 125 278 (accept_3_2 91 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 125 278 (Polychromatic418967fa.accept_13_12_8_5_1_976 90 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 125 278 (Polychromatic418967fa.accept_15_14_5_8_1_3175 89 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 125 278 (accept_3_2 88 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 87 125 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 125 278
  (Polychromatic418967fa.accept_15_11_5_8_1_3157 86 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 125 278 (accept_3_2 85 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 125 278 (Polychromatic418967fa.accept_11_7_4_3_1_302 84 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 83 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 125 278 (accept_3_2 82 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 125 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 81 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 125 278
  (Polychromatic418967fa.accept_12_8_5_2_1_746 80 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 125 278 (accept_3_2 79 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 125 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 78 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 125 278 (Polychromatic418967fa.accept_10_7_5_8_1_1167 77 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 125 278 (accept_3_2 76 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 75 125 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 125 278
  (Polychromatic418967fa.accept_7_4_6_5_1_141 74 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 125 278 (accept_3_2 73 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 125 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 72 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 71 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 125 278 (accept_3_2 70 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 125 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 69 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 125 278
  (Polychromatic418967fa.accept_12_8_5_2_1_746 68 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 125 278 (accept_3_2 67 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 125 278 (Polychromatic418967fa.accept_13_1_8_5_1_2315 66 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 125 278 (Polychromatic418967fa.accept_19_8_11_12_1_6165 65 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 125 278 (accept_3_2 64 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 63 125 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 125 278
  (Polychromatic418967fa.accept_10_2_5_8_1_139 62 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 125 278 (accept_3_2 61 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 125 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 60 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 59 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 125 278 (accept_3_2 58 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 125 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 57 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 125 278
  (Polychromatic418967fa.accept_12_8_5_2_1_746 56 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 125 278 (accept_3_2 55 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 125 278 (Polychromatic418967fa.accept_22_10_15_14_1_11040 54 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 53 125 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 53 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 125 278 (accept_3_2 52 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 51 125 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 125 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 50 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 125 278 (accept_3_2 49 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 125 278 (Polychromatic418967fa.accept_14_6_13_12_1_810 48 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 47 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 125 278 (accept_3_2 46 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 125 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 45 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 125 278
  (Polychromatic418967fa.accept_12_8_5_2_1_746 44 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 125 278 (accept_3_2 43 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 125 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 42 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 125 278 (Polychromatic418967fa.accept_15_11_5_8_1_3157 41 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 125 278 (accept_3_2 40 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 39 125 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 125 278
  (Polychromatic418967fa.accept_13_12_8_5_1_976 38 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 125 278 (accept_3_2 37 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 125 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 36 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 35 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 125 278 (accept_3_2 34 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 125 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 33 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 125 278
  (Polychromatic418967fa.accept_7_4_6_5_1_141 32 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 125 278 (accept_3_2 31 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 125 278 (Polychromatic418967fa.accept_20_10_5_18_1_5627 30 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 125 278 (Polychromatic418967fa.accept_7_1_6_5_1_39 29 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 125 278 (accept_3_2 28 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 27 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 125 278
  (Polychromatic418967fa.accept_15_11_5_8_1_3157 26 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 125 278 (accept_3_2 25 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 125 278 (Polychromatic418967fa.accept_19_5_11_12_1_11765 24 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 23 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 23 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 125 278 (accept_3_2 22 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 125 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 21 125 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 125 278
  (Polychromatic418967fa.accept_12_8_5_2_1_746 20 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 125 278 (accept_3_2 19 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 125 278 (Polychromatic418967fa.accept_7_4_6_5_1_141 18 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 125 278 (Polychromatic418967fa.accept_10_7_5_8_1_1167 17 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 125 278 (accept_3_2 16 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 15 125 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 125 278
  (Polychromatic418967fa.accept_13_1_8_5_1_2315 14 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 125 278 (accept_3_2 13 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 125 278 (Polychromatic418967fa.accept_10_2_5_8_1_139 12 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 11 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 125 278 (accept_3_2 10 125 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 125 278 (Polychromatic418967fa.accept_6_3_5_2_1_12 9 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 125 278
  (Polychromatic418967fa.accept_7_1_6_5_1_39 8 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 125 278 (accept_3_2 7 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  125 278 (Polychromatic418967fa.accept_14_6_13_12_1_810 6 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 125 278 (Polychromatic418967fa.accept_18_5_17_8_1_2984 5 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 125 278 (accept_3_2 4 125 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 125 278 (Polychromatic418967fa.accept_4_3_1_2_1_62 3 125 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 125 278
  (Polychromatic418967fa.accept_10_2_5_8_1_139 2 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 125 278 (accept_3_2 1 125 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 125
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 124 278 (allA_of_3_0 124 124 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 123 278
  (allA_succ_of_accept 122 123 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 122 123 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 123 278 (accept_3_2 121 123 278 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 120 123 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 120 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 123 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 119 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 123 278 (accept_3_2 118 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 123 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 117 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 123 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 116 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 123 278 (accept_3_2 115 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 123 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 114 123
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 123 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 113 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 123 278 (accept_3_2 112 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 123 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 111 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 123 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 110 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 123 278 (accept_3_2 109 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 123 278 (Polychromatic418967fa.accept_13_4_6_5_1_2333 108 123
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 123 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 107 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 123 278 (accept_3_2 106 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 123 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 105 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 123 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 104 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 123 278 (accept_3_2 103 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 123 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 102 123
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 123 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 101 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 123 278 (accept_3_2 100 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 123 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 99 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 123 278 (Polychromatic418967fa.accept_16_2_11_6_1_737 98 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 123 278 (accept_3_2 97 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 123 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 96 123
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 123 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 95 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 123 278 (accept_3_2 94 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 123 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 93 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 123 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 92 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 123 278 (accept_3_2 91 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 123 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 90 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 123 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 89 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 123 278 (accept_3_2 88 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 123 278 (Polychromatic418967fa.accept_15_12_3_8_1_5245 87 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 123 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 86 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 123 278 (accept_3_2 85 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 123 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 84 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 123 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 83 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 123 278 (accept_3_2 82 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 123 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 81 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 123 278 (Polychromatic418967fa.accept_15_5_3_8_1_748 80 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 123 278 (accept_3_2 79 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 123 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 78 123 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 123 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 77 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 123 278 (accept_3_2 76 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 123 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 75 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 123 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 74 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 123 278 (accept_3_2 73 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 123 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 72 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 123 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 71 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 123 278 (accept_3_2 70 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 123 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 69 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 123 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 68 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 123 278 (accept_3_2 67 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 123 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 66 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 123 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 65 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 123 278 (accept_3_2 64 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 123 278 (Polychromatic418967fa.accept_13_11_6_5_1_2339 63 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 123 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 62 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 123 278 (accept_3_2 61 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 123 278 (Polychromatic418967fa.accept_19_3_9_12_1_6253 60 123 278
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 123 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 59 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 123 278 (accept_3_2 58 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 123 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 57 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 123 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 56 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 123 278 (accept_3_2 55 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 123 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 54 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 123 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 53 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 123 278 (accept_3_2 52 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 123 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 51 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 123 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 50 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 123 278 (accept_3_2 49 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 123 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 48 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 123 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 47 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 123 278 (accept_3_2 46 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 123 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 45 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 123 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 44 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 123 278 (accept_3_2 43 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 123 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 42 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 123 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 41 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 123 278 (accept_3_2 40 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 123 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 39 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 123 278 (Polychromatic418967fa.accept_9_2_6_8_1_321 38 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 123 278 (accept_3_2 37 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 123 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 36 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 123 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 35 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 123 278 (accept_3_2 34 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 123 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 33 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 123 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 32 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 123 278 (accept_3_2 31 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 123 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 30 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 123 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 29 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 123 278 (accept_3_2 28 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 123 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 27 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 123 278 (Polychromatic418967fa.accept_10_6_3_8_1_1660 26 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 123 278 (accept_3_2 25 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 123 278 (Polychromatic418967fa.accept_13_11_6_5_1_2339 24 123
  278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 123 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 23 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 123 278 (accept_3_2 22 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 123 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 21 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 123 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 20 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 123 278 (accept_3_2 19 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 123 278 (Polychromatic418967fa.accept_12_6_3_2_1_743 18 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 123 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 17 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 123 278 (accept_3_2 16 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 123 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 15 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 123 278 (Polychromatic418967fa.accept_9_5_6_8_1_101 14 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 123 278 (accept_3_2 13 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 123 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 12 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 123 278
  (Polychromatic418967fa.accept_6_5_3_2_1_68 11 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 123 278 (accept_3_2 10 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  123 278 (Polychromatic418967fa.accept_4_1_3_2_1_3 9 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 123 278 (Polychromatic418967fa.accept_7_1_4_5_1_35 8 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 123 278 (accept_3_2 7 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 123 278 (Polychromatic418967fa.accept_7_6_4_5_1_314 6 123 278 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 123 278
  (Polychromatic418967fa.accept_4_1_3_2_1_3 5 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 123 278 (accept_3_2 4 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  123 278 (Polychromatic418967fa.accept_9_3_6_8_1_308 3 123 278 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 123 278 (Polychromatic418967fa.accept_7_2_4_5_1_313 2 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 123 278 (accept_3_2 1 123 278 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 123
  278)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (Polychromatic418967fa.branch_278_segment_000))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


