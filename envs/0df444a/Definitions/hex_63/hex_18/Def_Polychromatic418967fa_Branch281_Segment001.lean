-- Prove2me | Definitions.hex_63.hex_18.Def_Polychromatic418967fa_Branch281_Segment001
-- name    : Polychromatic418967fa_Branch281_Segment001
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:56:35.50319+00:00
-- url     : https://prove2.me/theorems/63180de2-735f-43a4-a60f-679252fd020d
-- title:
--   Polychromatic branch proof segment
-- statement:
--   Checked segment of the pinned Polychromatic branch proof. Kernel types, definition values and allowed axioms match the original proof.
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/FourThree/Compute.lean

import Definitions.hex_c1.hex_a3.Def_Polychromatic418967fa_Helpers016
import Definitions.hex_32.hex_d9.Def_Polychromatic418967fa_Branch281_Segment000
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.defProp false

def Polychromatic418967fa.branch_281_segment_001 : allB 182 281 :=
  allB_succ' 101 181 281 (Eq.refl Bool.true) (allA_of_3_0 101 181 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 102 180 281 (Eq.refl Bool.true) (allA_succ_of_accept 101 180 281
  (Polychromatic418967fa.accept_7_3_5_1_1_72 101 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 180 281 (accept_3_2 100 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 180 281 (Polychromatic418967fa.accept_19_4_9_15_1_6405 99 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 180 281 (Polychromatic418967fa.accept_17_13_10_9_1_946 98 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 180 281 (accept_3_2 97 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 180 281 (Polychromatic418967fa.accept_23_4_19_5_1_14120 96 180
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 180 281
  (Polychromatic418967fa.accept_7_4_5_1_1_418 95 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 180 281 (accept_3_2 94 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 180 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 93 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 180 281 (Polychromatic418967fa.accept_13_1_11_8_1_2562 92 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 180 281 (accept_3_2 91 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 180 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 90 180 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 180 281
  (Polychromatic418967fa.accept_19_13_9_15_1_11989 89 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 180 281 (accept_3_2 88 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 87 180 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 87 180 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 180 281 (Polychromatic418967fa.accept_17_1_10_9_1_3884 86 180
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 180 281 (accept_3_2 85 180
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 180 281
  (Polychromatic418967fa.accept_13_6_11_8_1_1111 84 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 180 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 83 180 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 180 281 (accept_3_2 82 180 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 180 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 81 180 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 180 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 80
  180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 180 281 (accept_3_2 79
  180 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 180 281
  (Polychromatic418967fa.accept_16_14_4_9_1_1646 78 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 180 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 77 180 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 180 281 (accept_3_2 76 180 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 180 281 (Polychromatic418967fa.accept_13_10_11_8_1_1770 75 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 180 281
  (Polychromatic418967fa.accept_7_4_5_1_1_418 74 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 180 281 (accept_3_2 73 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 180 281 (Polychromatic418967fa.accept_16_8_4_9_1_4666 72 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 180 281 (Polychromatic418967fa.accept_13_6_11_8_1_1111 71 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 180 281 (accept_3_2 70 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 180 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 69 180 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 180 281
  (Polychromatic418967fa.accept_11_2_4_6_1_2412 68 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 180 281 (accept_3_2 67 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 180 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 66 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 180 281 (Polychromatic418967fa.accept_22_21_4_17_1_17270 65 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 180 281 (accept_3_2 64 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 180 281 (Polychromatic418967fa.accept_19_6_9_15_1_3694 63 180
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 180 281
  (Polychromatic418967fa.accept_7_6_5_1_1_416 62 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 180 281 (accept_3_2 61 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 180 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 60 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 180 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 59 180 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 180 281 (accept_3_2 58 180 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 180 281 (Polychromatic418967fa.accept_11_2_4_6_1_2412 57 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 180 281
  (Polychromatic418967fa.accept_13_4_11_8_1_1768 56 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 180 281 (accept_3_2 55 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 180 281 (Polychromatic418967fa.accept_17_3_10_9_1_8970 54 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 180 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 53 180 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 180 281 (accept_3_2 52 180 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 180 281 (Polychromatic418967fa.accept_19_13_9_15_1_11989 51 180 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 180 281
  (Polychromatic418967fa.accept_17_16_10_9_1_11361 50 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 180 281 (accept_3_2 49 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 180 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 48 180 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 180 281 (Polychromatic418967fa.accept_17_13_10_9_1_946 47 180
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 180 281 (accept_3_2 46 180
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 180 281
  (Polychromatic418967fa.accept_7_3_5_1_1_72 45 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 180 281 (Polychromatic418967fa.accept_16_12_4_9_1_4633 44 180 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 180 281 (accept_3_2 43 180 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 180 281 (Polychromatic418967fa.accept_13_3_11_8_1_1094 42 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 180 281
  (Polychromatic418967fa.accept_7_6_5_1_1_416 41 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 180 281 (accept_3_2 40 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 180 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 39 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 180 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 38 180 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 180 281 (accept_3_2 37 180 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 180 281 (Polychromatic418967fa.accept_13_10_11_8_1_1770 36 180 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 180 281
  (Polychromatic418967fa.accept_11_2_4_6_1_2412 35 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 180 281 (accept_3_2 34 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 180 281 (Polychromatic418967fa.accept_17_16_10_9_1_11361 33 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 32 180 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 32 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 180 281 (accept_3_2 31 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 180 281 (Polychromatic418967fa.accept_13_4_11_8_1_1768 30 180
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 180 281
  (Polychromatic418967fa.accept_8_5_4_1_1_111 29 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 180 281 (accept_3_2 28 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 180 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 27 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 180 281 (Polychromatic418967fa.accept_21_5_12_8_1_6807 26 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 180 281 (accept_3_2 25 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 180 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 24 180 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 180 281
  (Polychromatic418967fa.accept_13_10_11_8_1_1770 23 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 180 281 (accept_3_2 22 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 180 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 21 180 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 180 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 20 180 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 180 281 (accept_3_2 19 180 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 180 281 (Polychromatic418967fa.accept_7_4_5_1_1_418
  18 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 180 281
  (Polychromatic418967fa.accept_7_3_5_1_1_72 17 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 180 281 (accept_3_2 16 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 180 281 (Polychromatic418967fa.accept_21_15_12_8_1_5275 15 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 180 281 (Polychromatic418967fa.accept_13_1_11_8_1_2562 14 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 180 281 (accept_3_2 13 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 180 281 (Polychromatic418967fa.accept_16_12_4_9_1_4633 12 180
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 180 281
  (Polychromatic418967fa.accept_7_4_5_1_1_418 11 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 180 281 (accept_3_2 10 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  180 281 (Polychromatic418967fa.accept_13_9_11_8_1_195 9 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 180 281 (Polychromatic418967fa.accept_16_8_4_9_1_4666 8 180 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 180 281 (accept_3_2 7 180 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 180 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 6 180 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 180 281
  (Polychromatic418967fa.accept_8_5_4_1_1_111 5 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 180 281 (accept_3_2 4 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  180 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 3 180 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 180 281 (Polychromatic418967fa.accept_11_2_4_6_1_2412 2 180 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 180 281 (accept_3_2 1 180 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 180
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  103 179 281 (Eq.refl Bool.true) (allA_succ_of_accept 102 179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 179 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 179 281
  (Polychromatic418967fa.accept_7_3_4_1_1_71 101 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 179 281 (accept_3_2 100 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 179 281 (Polychromatic418967fa.accept_19_4_8_15_1_585 99 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 98 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 179 281 (accept_3_2 97 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 179 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 96 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 179 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 95 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 179 281 (accept_3_2 94 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 179 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 93 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 179 281 (Polychromatic418967fa.accept_10_2_9_1_1_185 92 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 179 281 (accept_3_2 91 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 179 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 179 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 89 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 179 281 (accept_3_2 88 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 179 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 87 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 86 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 179 281 (accept_3_2 85 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 179 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 84 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 179 281
  (Polychromatic418967fa.accept_13_5_10_8_1_1127 83 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 179 281 (accept_3_2 82 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 179 281 (Polychromatic418967fa.accept_21_18_11_8_1_5273 81 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 179 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 80 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 179 281 (accept_3_2 79 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 179 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 77 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 179 281 (accept_3_2 76 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 179 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 75 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 74 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 179 281 (accept_3_2 73 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 179 281 (Polychromatic418967fa.accept_10_2_9_1_1_185 72 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 179 281
  (Polychromatic418967fa.accept_16_7_3_9_1_2557 71 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 179 281 (accept_3_2 70 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 179 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 69 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 179 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 68 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 179 281 (accept_3_2 67 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 179 281
  (Polychromatic418967fa.accept_10_5_9_1_1_187 65 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 179 281 (accept_3_2 64 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 179 281 (Polychromatic418967fa.accept_11_8_3_6_1_1855 63 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 179 281 (accept_3_2 61 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 179 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 60 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 179 281
  (Polychromatic418967fa.accept_7_3_4_1_1_71 59 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 179 281 (accept_3_2 58 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 179 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 57 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 179 281 (Polychromatic418967fa.accept_13_4_10_8_1_1817 56 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 179 281 (accept_3_2 55 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 179 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 179 281
  (Polychromatic418967fa.accept_11_9_3_6_1_797 53 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 179 281 (accept_3_2 52 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 179 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 51 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 179 281 (accept_3_2 49 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 179 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 48 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 179 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 47 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 179 281 (accept_3_2 46 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 179 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 45 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 179 281 (Polychromatic418967fa.accept_13_5_10_8_1_1127 44 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 179 281 (accept_3_2 43 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 179 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 179 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 41 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 179 281 (accept_3_2 40 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 179 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 39 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 179 281 (accept_3_2 37 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 179 281 (Polychromatic418967fa.accept_19_17_8_15_1_6448 36 179 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 179 281
  (Polychromatic418967fa.accept_10_5_9_1_1_187 35 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 179 281 (accept_3_2 34 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 179 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 33 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 179 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 32 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 179 281 (accept_3_2 31 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 179 281
  (Polychromatic418967fa.accept_23_6_18_5_1_15742 29 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 179 281 (accept_3_2 28 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 179 281 (Polychromatic418967fa.accept_15_12_14_11_1_4375 27 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 26
  179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 179 281 (accept_3_2 25
  179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 179 281
  (Polychromatic418967fa.accept_7_3_4_1_1_71 24 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 179 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 23 179 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 179 281 (accept_3_2 22 179 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 179 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 21 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 179 281 (Polychromatic418967fa.accept_11_9_3_6_1_797
  20 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 179 281 (accept_3_2 19
  179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 179 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 179 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 17 179 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 179 281 (accept_3_2 16 179 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 179 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 15 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 14
  179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 179 281 (accept_3_2 13
  179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 179 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 12 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 179 281 (Polychromatic418967fa.accept_13_11_10_8_1_1804 11 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 179 281 (accept_3_2 10 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 179 281 (Polychromatic418967fa.accept_11_9_3_6_1_797 9 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 179 281
  (Polychromatic418967fa.accept_10_8_9_1_1_189 8 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 179 281 (accept_3_2 7 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  179 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 179 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 5 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 179 281 (accept_3_2 4 179 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 179 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 3 179 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 179 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 179 281 (accept_3_2 1 179 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 179
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  104 178 281 (Eq.refl Bool.true) (allA_of_3_0 104 178 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 105 177
  281 (Eq.refl Bool.true) (allA_succ_of_accept 104 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 104 177 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 177 281 (accept_3_2 103 177 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 177 281 (Polychromatic418967fa.accept_9_3_6_2_1_160
  102 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 177 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 101 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 177 281 (accept_3_2 100 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 177 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 99 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 98 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 177 281 (accept_3_2 97 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 177 281 (Polychromatic418967fa.accept_10_6_7_1_1_1297 96 177 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 177 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 95 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 177 281 (accept_3_2 94 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 177 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 93 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 92 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 177 281 (accept_3_2 91 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 177 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 90 177 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 177 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 89 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 177 281 (accept_3_2 88 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 177 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 87 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 86 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 177 281 (accept_3_2 85 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 177 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 84 177 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 177 281
  (Polychromatic418967fa.accept_7_6_2_1_1_214 83 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 177 281 (accept_3_2 82 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 177 281 (Polychromatic418967fa.accept_18_9_15_11_1_5693 81 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 80 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 177 281 (accept_3_2 79 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 177 281 (Polychromatic418967fa.accept_14_8_9_1_1_3313 78 177 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 177 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 77 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 177 281 (accept_3_2 76 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 177 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 75 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 74 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 177 281 (accept_3_2 73 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 177 281 (Polychromatic418967fa.accept_16_8_1_9_1_847 72 177 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 177 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 71 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 177 281 (accept_3_2 70 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 177 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 69 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 68 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 177 281 (accept_3_2 67 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 177 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 66 177 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 177 281
  (Polychromatic418967fa.accept_22_21_1_17_1_14178 65 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 177 281 (accept_3_2 64 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 177 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 63 177 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 62 177 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 177 281 (accept_3_2 61 177 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 177 281 (Polychromatic418967fa.accept_11_5_1_6_1_774
  60 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 177 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 59 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 177 281 (accept_3_2 58 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 177 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 57 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 56 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 177 281 (accept_3_2 55 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 177 281 (Polychromatic418967fa.accept_10_4_7_1_1_471 54 177 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 177 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 53 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 177 281 (accept_3_2 52 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 177 281 (Polychromatic418967fa.accept_11_7_1_6_1_1281 51 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 50 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 177 281 (accept_3_2 49 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 177 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 48 177 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 177 281
  (Polychromatic418967fa.accept_19_9_6_15_1_9256 47 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 177 281 (accept_3_2 46 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 177 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 45 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 44 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 177 281 (accept_3_2 43 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 177 281 (Polychromatic418967fa.accept_16_10_1_9_1_4622 42 177 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 177 281
  (Polychromatic418967fa.accept_7_6_2_1_1_214 41 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 177 281 (accept_3_2 40 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 177 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 39 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 38 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 177 281 (accept_3_2 37 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 177 281 (Polychromatic418967fa.accept_10_6_7_1_1_1297 36 177 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 177 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 35 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 177 281 (accept_3_2 34 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 177 281 (Polychromatic418967fa.accept_21_12_9_8_1_2370 33 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 32 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 177 281 (accept_3_2 31 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 177 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 30 177 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 177 281
  (Polychromatic418967fa.accept_11_7_1_6_1_1281 29 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 177 281 (accept_3_2 28 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 177 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 27 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 26 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 177 281 (accept_3_2 25 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 177 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 24 177 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 177 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 23 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 177 281 (accept_3_2 22 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 177 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 21 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 20 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 177 281 (accept_3_2 19 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 177 281 (Polychromatic418967fa.accept_11_7_1_6_1_1281 18 177 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 177 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 17 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 177 281 (accept_3_2 16 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 177 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 15 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 14 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 177 281 (accept_3_2 13 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 177 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 12 177 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 177 281
  (Polychromatic418967fa.accept_19_11_6_15_1_14622 11 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 177 281 (accept_3_2 10 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 177 281 (Polychromatic418967fa.accept_18_9_15_11_1_5693 9 177 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 8 177 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 177 281 (accept_3_2 7 177 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 177 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 6
  177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 177 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 5 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 177 281 (accept_3_2 4 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  177 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 3 177 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 177 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 2 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 177 281 (accept_3_2 1 177 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 177
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 106 176 281 (Eq.refl Bool.true) (allA_succ_of_accept 105 176 281
  (Polychromatic418967fa.accept_6_3_2_5_1_32 105 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 176 281 (Polychromatic418967fa.accept_19_9_5_15_1_2544 104 176 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 176 281 (accept_3_2 103 176 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 102 176 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 102 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 176 281
  (Polychromatic418967fa.accept_13_10_7_8_1_1794 101 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 176 281 (accept_3_2 100 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 99 176 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 176 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 98 176 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 176 281 (accept_3_2 97 176 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 176 281 (Polychromatic418967fa.accept_9_6_5_2_1_421
  96 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 176 281
  (Polychromatic418967fa.accept_10_5_6_1_1_836 95 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 176 281 (accept_3_2 94 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 176 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 92 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 176 281 (accept_3_2 91 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 176 281 (Polychromatic418967fa.accept_13_12_7_8_1_1104 90 176
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 176 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 89 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 176 281 (accept_3_2 88 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 87 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 176 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 86 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 176 281 (accept_3_2 85 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 176 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 84 176 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 176 281
  (Polychromatic418967fa.accept_17_15_6_9_1_13743 83 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 176 281 (accept_3_2 82 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 81 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 176 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 176 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 80 176 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 176 281 (accept_3_2 79 176 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 176 281 (Polychromatic418967fa.accept_9_6_5_2_1_421
  78 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 176 281
  (Polychromatic418967fa.accept_10_7_6_1_1_486 77 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 176 281 (accept_3_2 76 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 75 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 176 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 74 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 176 281 (accept_3_2 73 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 176 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 72 176
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 176 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 71 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 176 281 (accept_3_2 70 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 176 281 (Polychromatic418967fa.accept_13_3_7_8_1_4192 68 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 176 281 (accept_3_2 67 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 176 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 66 176 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 176 281
  (Polychromatic418967fa.accept_10_5_6_1_1_836 65 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 176 281 (accept_3_2 64 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 63 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 176 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 62 176 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 176 281 (accept_3_2 61 176 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 176 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 60 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 176 281
  (Polychromatic418967fa.accept_17_8_6_9_1_7768 59 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 176 281 (accept_3_2 58 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 176 281 (Polychromatic418967fa.accept_18_2_14_11_1_3139 56 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 176 281 (accept_3_2 55 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 176 281 (Polychromatic418967fa.accept_13_2_7_8_1_4221 54 176
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 176 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 53 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 176 281 (accept_3_2 52 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 51 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 176 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 50 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 176 281 (accept_3_2 49 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 176 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 48 176 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 176 281
  (Polychromatic418967fa.accept_10_7_6_1_1_486 47 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 176 281 (accept_3_2 46 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 176 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 44 176 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 176 281 (accept_3_2 43 176 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 176 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 42 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 176 281
  (Polychromatic418967fa.accept_13_2_7_8_1_4221 41 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 176 281 (accept_3_2 40 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 39 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 176 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 38 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 176 281 (accept_3_2 37 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 176 281 (Polychromatic418967fa.accept_13_10_7_8_1_1794 36 176
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 176 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 35 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 176 281 (accept_3_2 34 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 176 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 32 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 176 281 (accept_3_2 31 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 176 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 30 176 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 176 281
  (Polychromatic418967fa.accept_13_3_7_8_1_4192 29 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 176 281 (accept_3_2 28 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 27 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 176 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 26 176 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 176 281 (accept_3_2 25 176 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 176 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 24 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 176 281
  (Polychromatic418967fa.accept_13_10_7_8_1_1794 23 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 176 281 (accept_3_2 22 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 176 281 (Polychromatic418967fa.accept_17_3_6_9_1_2761 20 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 176 281 (accept_3_2 19 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 176 281 (Polychromatic418967fa.accept_20_18_16_1_1_8850 18 176
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 176 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 17 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 176 281 (accept_3_2 16 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 15 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 176 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 14 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 176 281 (accept_3_2 13 176 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 176 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 12 176 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 176 281
  (Polychromatic418967fa.accept_19_11_5_15_1_2436 11 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 176 281 (accept_3_2 10 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 176 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 176 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 8 176 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 176 281 (accept_3_2 7 176 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 176 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 6
  176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 176 281
  (Polychromatic418967fa.accept_10_5_6_1_1_836 5 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 176 281 (accept_3_2 4 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  176 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 3 176 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 176 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 2 176 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 176 281 (accept_3_2 1 176 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 176
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 107 175 281 (Eq.refl Bool.true) (allA_of_3_0 107 175 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 108 174 281 (Eq.refl Bool.true) (allA_succ_of_accept 107 174 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 107 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 174 281 (accept_3_2 106 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 174 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 105 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 174 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 104 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 174 281 (accept_3_2 103 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 174 281 (Polychromatic418967fa.accept_11_3_9_6_1_105 102 174
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 174 281
  (Polychromatic418967fa.accept_13_10_5_8_1_2555 101 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 174 281 (accept_3_2 100 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 174 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 174 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 174 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 98 174 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 174 281 (accept_3_2 97 174 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 174 281 (Polychromatic418967fa.accept_7_5_6_1_1_407
  96 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 174 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 95 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 174 281 (accept_3_2 94 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 174 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 93 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 174 281 (Polychromatic418967fa.accept_13_1_5_8_1_207 92 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 174 281 (accept_3_2 91 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 174 281 (Polychromatic418967fa.accept_13_12_5_8_1_1101 90 174
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 174 281
  (Polychromatic418967fa.accept_7_5_6_1_1_407 89 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 174 281 (accept_3_2 88 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 174 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 174 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 86 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 174 281 (accept_3_2 85 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 174 281 (Polychromatic418967fa.accept_16_4_14_9_1_4657 84 174 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 174 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 83 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 174 281 (accept_3_2 82 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 174 281 (Polychromatic418967fa.accept_13_3_5_8_1_1099 81 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 174 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 80 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 174 281 (accept_3_2 79 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 174 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 78 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 174 281
  (Polychromatic418967fa.accept_9_5_3_2_1_171 77 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 174 281 (accept_3_2 76 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 174 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 174 281 (Polychromatic418967fa.accept_19_17_3_15_1_9284 74 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 174 281 (accept_3_2 73 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 174 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 72 174 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 174 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 71 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 174 281 (accept_3_2 70 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 174 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 69 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 174 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 68 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 174 281 (accept_3_2 67 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 174 281 (Polychromatic418967fa.accept_13_1_5_8_1_207 66 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 174 281
  (Polychromatic418967fa.accept_7_2_6_1_1_73 65 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 174 281 (accept_3_2 64 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 174 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 174 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 62 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 174 281 (accept_3_2 61 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 174 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 60 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 174 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 174 281 (accept_3_2 58 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 174 281 (Polychromatic418967fa.accept_10_7_4_1_1_1319 57 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 174 281 (Polychromatic418967fa.accept_19_18_3_15_1_3765 56 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 174 281 (accept_3_2 55 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 174 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 54 174 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 174 281
  (Polychromatic418967fa.accept_9_8_3_2_1_417 53 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 174 281 (accept_3_2 52 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 174 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 174 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 50 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 174 281 (accept_3_2 49 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 174 281 (Polychromatic418967fa.accept_17_14_4_9_1_2792 48 174 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 174 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 174 281 (accept_3_2 46 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 174 281 (Polychromatic418967fa.accept_10_5_4_1_1_842 45 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 174 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 44 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 174 281 (accept_3_2 43 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 174 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 42 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 174 281
  (Polychromatic418967fa.accept_9_5_3_2_1_171 41 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 174 281 (accept_3_2 40 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 174 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 174 281 (Polychromatic418967fa.accept_13_12_5_8_1_1101 38 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 174 281 (accept_3_2 37 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 174 281 (Polychromatic418967fa.accept_11_3_9_6_1_105 36 174
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 174 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 174 281 (accept_3_2 34 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 174 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 33 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 174 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 32 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 174 281 (accept_3_2 31 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 174 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 30 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 174 281
  (Polychromatic418967fa.accept_13_3_5_8_1_1099 29 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 174 281 (accept_3_2 28 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 174 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 174 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 26 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 174 281 (accept_3_2 25 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 174 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 24 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 174 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 174 281 (accept_3_2 22 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 174 281 (Polychromatic418967fa.accept_14_7_6_1_1_1656 21 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 174 281 (Polychromatic418967fa.accept_15_5_9_11_1_4398 20 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 174 281 (accept_3_2 19 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 174 281 (Polychromatic418967fa.accept_19_18_3_15_1_3765 18 174
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 174 281
  (Polychromatic418967fa.accept_9_8_3_2_1_417 17 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 174 281 (accept_3_2 16 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 174 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 174 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 14 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 174 281 (accept_3_2 13 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 174 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 174 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 11 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 174 281 (accept_3_2 10 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  174 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 9 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 174 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 8 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 174 281 (accept_3_2 7 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 174 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 6 174 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 174 281
  (Polychromatic418967fa.accept_7_5_6_1_1_407 5 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 174 281 (accept_3_2 4 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  174 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 174 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 174 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 2 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 174 281 (accept_3_2 1 174 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 174
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 109 173 281 (Eq.refl Bool.true) (allA_succ_of_accept 108 173 281
  (Polychromatic418967fa.accept_7_3_5_1_1_72 108 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 173 281 (Polychromatic418967fa.accept_21_2_5_8_1_433 107 173 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 173 281 (accept_3_2 106 173 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 173 281 (Polychromatic418967fa.accept_24_9_5_17_1_10613 105 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 173 281
  (Polychromatic418967fa.accept_7_6_5_1_1_416 104 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 173 281 (accept_3_2 103 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 173 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 102 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 173 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 101 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 173 281 (accept_3_2 100 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 173 281 (Polychromatic418967fa.accept_21_15_5_8_1_17228 99 173
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 173 281
  (Polychromatic418967fa.accept_10_8_3_1_1_1316 98 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 173 281 (accept_3_2 97 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 173 281 (Polychromatic418967fa.accept_17_11_3_9_1_6387 96 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 173 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 95 173 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 173 281 (accept_3_2 94 173 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 173 281 (Polychromatic418967fa.accept_15_3_8_11_1_4386 93 173 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 173 281
  (Polychromatic418967fa.accept_8_4_5_1_1_299 92 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 173 281 (accept_3_2 91 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 173 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 90 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 173 281 (Polychromatic418967fa.accept_13_11_4_8_1_1098 89 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 173 281 (accept_3_2 88 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 173 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 87 173 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 173 281
  (Polychromatic418967fa.accept_16_6_13_9_1_4690 86 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 173 281 (accept_3_2 85 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 173 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 84 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 173 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 83 173 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 173 281 (accept_3_2 82 173 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 173 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 81 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 173 281
  (Polychromatic418967fa.accept_7_3_5_1_1_72 80 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 173 281 (accept_3_2 79 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 173 281 (Polychromatic418967fa.accept_10_8_3_1_1_1316 78 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 173 281 (Polychromatic418967fa.accept_13_12_4_8_1_1120 77 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 173 281 (accept_3_2 76 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 173 281 (Polychromatic418967fa.accept_13_10_4_8_1_2570 75 173
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 173 281
  (Polychromatic418967fa.accept_7_4_5_1_1_418 74 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 173 281 (accept_3_2 73 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 173 281 (Polychromatic418967fa.accept_10_2_3_1_1_481 72 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 173 281 (Polychromatic418967fa.accept_16_7_13_9_1_1653 71 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 173 281 (accept_3_2 70 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 173 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 69 173 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 173 281
  (Polychromatic418967fa.accept_8_4_5_1_1_299 68 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 173 281 (accept_3_2 67 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 173 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 66 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 173 281 (Polychromatic418967fa.accept_15_5_8_11_1_2350 65 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 173 281 (accept_3_2 64 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 173 281 (Polychromatic418967fa.accept_13_11_4_8_1_1098 63 173
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 173 281
  (Polychromatic418967fa.accept_7_6_5_1_1_416 62 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 173 281 (accept_3_2 61 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 173 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 60 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 173 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 59 173 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 173 281 (accept_3_2 58 173 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 173 281 (Polychromatic418967fa.accept_15_12_8_11_1_4383 57 173 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 173 281
  (Polychromatic418967fa.accept_19_18_2_15_1_3718 56 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 173 281 (accept_3_2 55 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 173 281 (Polychromatic418967fa.accept_16_6_13_9_1_4690 54 173 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 173 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 53 173 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 173 281 (accept_3_2 52 173 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 173 281
  (Polychromatic418967fa.accept_13_12_4_8_1_1120 51 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 173 281 (Polychromatic418967fa.accept_13_11_4_8_1_1098 50 173 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 173 281 (accept_3_2 49 173 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 173 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 48 173 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 173 281 (Polychromatic418967fa.accept_11_3_8_6_1_788
  47 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 173 281 (accept_3_2 46
  173 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 173 281
  (Polychromatic418967fa.accept_7_3_5_1_1_72 45 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 173 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 44 173 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 173 281 (accept_3_2 43 173 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 173 281 (Polychromatic418967fa.accept_10_2_3_1_1_481 42 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 173 281
  (Polychromatic418967fa.accept_7_6_5_1_1_416 41 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 173 281 (accept_3_2 40 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 173 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 39 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 173 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 38 173 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 173 281 (accept_3_2 37 173 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 173 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 36 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 173 281
  (Polychromatic418967fa.accept_13_9_4_8_1_1752 35 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 173 281 (accept_3_2 34 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 173 281 (Polychromatic418967fa.accept_15_3_8_11_1_4386 33 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 173 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 32 173 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 173 281 (accept_3_2 31 173 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 173 281 (Polychromatic418967fa.accept_19_11_2_15_1_5062 30 173 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 173 281
  (Polychromatic418967fa.accept_22_7_19_17_1_9584 29 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 173 281 (accept_3_2 28 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 173 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 27 173 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 173 281 (Polychromatic418967fa.accept_24_2_5_17_1_12277 26 173
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 173 281 (accept_3_2 25 173
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 173 281
  (Polychromatic418967fa.accept_7_3_5_1_1_72 24 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 173 281 (Polychromatic418967fa.accept_13_10_4_8_1_2570 23 173 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 173 281 (accept_3_2 22 173 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 173 281 (Polychromatic418967fa.accept_16_5_13_9_1_2594 21 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 173 281
  (Polychromatic418967fa.accept_7_6_5_1_1_416 20 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 173 281 (accept_3_2 19 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 173 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 18 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 173 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 17 173 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 173 281 (accept_3_2 16 173 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 173 281 (Polychromatic418967fa.accept_21_15_5_8_1_17228 15 173 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 173 281
  (Polychromatic418967fa.accept_11_3_8_6_1_788 14 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 173 281 (accept_3_2 13 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 173 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 12 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 173 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 11 173 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 173 281 (accept_3_2 10 173 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 173 281 (Polychromatic418967fa.accept_13_9_4_8_1_1752 9 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 173 281
  (Polychromatic418967fa.accept_10_8_3_1_1_1316 8 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 173 281 (accept_3_2 7 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  173 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 6 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 173 281 (Polychromatic418967fa.accept_15_5_8_11_1_2350 5 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 173 281 (accept_3_2 4 173 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 173 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 3 173 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 173 281
  (Polychromatic418967fa.accept_10_2_3_1_1_481 2 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 173 281 (accept_3_2 1 173 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 173
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 110 172 281 (Eq.refl Bool.true) (allA_of_3_0 110 172 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 111 171 281 (Eq.refl Bool.true) (allA_succ_of_accept 110 171 281 (Polychromatic418967fa.accept_4_2_3_1_1_2
  110 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 171 281 (accept_3_2
  109 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 171 281
  (Polychromatic418967fa.accept_15_3_6_11_1_855 108 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 171 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 107 171 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 171 281 (accept_3_2 106 171 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 171 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 105 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 171 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 104 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 171 281 (accept_3_2 103 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 171 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 171 281 (Polychromatic418967fa.accept_13_10_2_8_1_2603 101 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 171 281 (accept_3_2 100 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 171 281 (Polychromatic418967fa.accept_15_9_6_11_1_1586 99 171
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 171 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 98 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 171 281 (accept_3_2 97 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 171 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 96 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 171 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 95 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 171 281 (accept_3_2 94 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 171 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 93 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 171 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 92 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 171 281 (accept_3_2 91 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 171 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 171 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 89 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 171 281 (accept_3_2 88 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 171 281 (Polychromatic418967fa.accept_18_15_9_11_1_4371 87 171 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 171 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 86 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 171 281 (accept_3_2 85 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 171 281 (Polychromatic418967fa.accept_13_6_2_8_1_1782 84 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 171 281 (Polychromatic418967fa.accept_17_15_1_9_1_10058 83 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 171 281 (accept_3_2 82 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 171 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 81 171 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 171 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 80 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 171 281 (accept_3_2 79 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 171 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 171 281 (Polychromatic418967fa.accept_15_2_6_11_1_1587 77 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 171 281 (accept_3_2 76 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 171 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 75 171 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 171 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 171 281 (accept_3_2 73 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 171 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 72 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 171 281 (Polychromatic418967fa.accept_13_6_2_8_1_1782 71 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 171 281 (accept_3_2 70 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 171 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 69 171
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 171 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 68 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 171 281 (accept_3_2 67 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 171 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 171 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 65 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 171 281 (accept_3_2 64 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 171 281 (Polychromatic418967fa.accept_15_3_6_11_1_855 63 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 171 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 171 281 (accept_3_2 61 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 171 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 60 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 171 281 (Polychromatic418967fa.accept_13_7_2_8_1_1746 59 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 171 281 (accept_3_2 58 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 171 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 57 171
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 171 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 56 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 171 281 (accept_3_2 55 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 171 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 171 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 53 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 171 281 (accept_3_2 52 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 171 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 51 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 171 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 171 281 (accept_3_2 49 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 171 281 (Polychromatic418967fa.accept_15_3_6_11_1_855 48 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 171 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 47 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 171 281 (accept_3_2 46 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 171 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 45 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 171 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 44 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 171 281 (accept_3_2 43 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 171 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 171 281 (Polychromatic418967fa.accept_23_18_10_5_1_14093 41 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 171 281 (accept_3_2 40 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 171 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 39 171 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 171 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 171 281 (accept_3_2 37 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 171 281 (Polychromatic418967fa.accept_13_10_2_8_1_2603 36 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 171 281 (Polychromatic418967fa.accept_15_5_6_11_1_854 35 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 171 281 (accept_3_2 34 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 171 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 33 171 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 171 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 32 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 171 281 (accept_3_2 31 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 171 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 171 281 (Polychromatic418967fa.accept_25_4_21_6_1_17269 29 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 171 281 (accept_3_2 28 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 171 281 (Polychromatic418967fa.accept_17_10_1_9_1_11372 27 171
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 171 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 171 281 (accept_3_2 25 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 171 281 (Polychromatic418967fa.accept_15_9_6_11_1_1586 24 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 171 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 23 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 171 281 (accept_3_2 22 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 171 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 21 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 171 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 20 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 171 281 (accept_3_2 19 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 171 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 171 281 (Polychromatic418967fa.accept_15_2_6_11_1_1587 17 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 171 281 (accept_3_2 16 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 171 281 (Polychromatic418967fa.accept_17_15_1_9_1_10058 15 171
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 171 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 171 281 (accept_3_2 13 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 171 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 12 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 171 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 11 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 171 281 (accept_3_2 10 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 171 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 9 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 171 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 8 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 171 281 (accept_3_2 7 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  171 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 171 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 5 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 171 281 (accept_3_2 4 171 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 171 281 (Polychromatic418967fa.accept_15_3_6_11_1_855 3 171 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 171 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 171 281 (accept_3_2 1 171 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 171
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 112 170 281 (Eq.refl Bool.true) (allA_succ_of_accept 111 170 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 111 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 170 281 (Polychromatic418967fa.accept_13_6_1_8_1_1116 110 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 170 281 (accept_3_2 109 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 108 170 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 108 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 170 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 107 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 170 281 (accept_3_2 106 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 170 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 105 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 170 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 104 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 170 281 (accept_3_2 103 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 170 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 102 170
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 170 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 101 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 170 281 (accept_3_2 100 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 170 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 170 281 (Polychromatic418967fa.accept_11_10_5_6_1_1842 98 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 170 281 (accept_3_2 97 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 170 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 96 170 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 170 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 95 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 170 281 (accept_3_2 94 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 170 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 170 281 (Polychromatic418967fa.accept_12_8_2_5_1_844 92 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 170 281 (accept_3_2 91 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 170 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 90 170 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 170 281
  (Polychromatic418967fa.accept_11_1_5_6_1_397 89 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 170 281 (accept_3_2 88 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 170 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 170 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 86 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 170 281 (accept_3_2 85 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 170 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 84 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 170 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 83 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 170 281 (accept_3_2 82 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 170 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 170 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 80 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 170 281 (accept_3_2 79 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 170 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 78 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 170 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 77 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 170 281 (accept_3_2 76 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 170 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 170 281 (Polychromatic418967fa.accept_13_9_1_8_1_1742 74 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 170 281 (accept_3_2 73 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 170 281 (Polychromatic418967fa.accept_13_7_1_8_1_1778 72 170
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 170 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 71 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 170 281 (accept_3_2 70 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 170 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 170 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 68 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 170 281 (accept_3_2 67 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 170 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 66 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 170 281
  (Polychromatic418967fa.accept_11_10_5_6_1_1842 65 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 170 281 (accept_3_2 64 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 170 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 170 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 62 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 170 281 (accept_3_2 61 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 170 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 60 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 170 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 170 281 (accept_3_2 58 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 170 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 170 281 (Polychromatic418967fa.accept_11_1_5_6_1_397 56 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 170 281 (accept_3_2 55 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 170 281 (Polychromatic418967fa.accept_11_10_5_6_1_1842 54 170
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 170 281
  (Polychromatic418967fa.accept_15_8_5_11_1_2358 53 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 170 281 (accept_3_2 52 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 170 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 170 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 50 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 170 281 (accept_3_2 49 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 170 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 48 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 170 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 170 281 (accept_3_2 46 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 170 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 170 281 (Polychromatic418967fa.accept_12_8_2_5_1_844 44 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 170 281 (accept_3_2 43 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 170 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 42 170 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 170 281
  (Polychromatic418967fa.accept_7_6_2_1_1_214 41 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 170 281 (accept_3_2 40 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 170 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 170 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 38 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 170 281 (accept_3_2 37 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 170 281 (Polychromatic418967fa.accept_14_8_2_1_1_1652 36 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 170 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 170 281 (accept_3_2 34 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 170 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 170 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 32 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 170 281 (accept_3_2 31 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 170 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 30 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 170 281
  (Polychromatic418967fa.accept_20_9_10_1_1_192 29 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 170 281 (accept_3_2 28 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 170 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 170 281 (Polychromatic418967fa.accept_19_7_18_15_1_5061 26 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 170 281 (accept_3_2 25 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 170 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 24 170 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 170 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 170 281 (accept_3_2 22 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 170 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 170 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 20 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 170 281 (accept_3_2 19 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 170 281 (Polychromatic418967fa.accept_13_5_1_8_1_1115 18 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 170 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 17 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 170 281 (accept_3_2 16 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 170 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 170 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 14 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 170 281 (accept_3_2 13 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 170 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 12 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 170 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 11 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 170 281 (accept_3_2 10 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  170 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 170 281 (Polychromatic418967fa.accept_12_8_2_5_1_844 8 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 170 281 (accept_3_2 7 170 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 170 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 6 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 170 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 5 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 170 281 (accept_3_2 4 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  170 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 170 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 170 281 (Polychromatic418967fa.accept_15_2_5_11_1_1563 2 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 170 281 (accept_3_2 1 170 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 170
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 113 169 281 (Eq.refl Bool.true) (allA_of_3_0 113 169 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 114 168 281 (Eq.refl Bool.true) (allA_succ_of_accept 113 168 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 113 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 168 281 (accept_3_2 112 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 168 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 111 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 168 281 (Polychromatic418967fa.accept_23_18_7_5_1_7475 110 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 168 281 (accept_3_2 109 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 168 281 (Polychromatic418967fa.accept_11_9_3_6_1_797 108 168
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 168 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 107 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 168 281 (accept_3_2 106 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 168 281 (Polychromatic418967fa.accept_13_1_12_8_1_1818 105 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 104 168 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 104 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 168 281 (accept_3_2 103 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 168 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 102 168
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 168 281
  (Polychromatic418967fa.accept_13_10_12_8_1_2550 101 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 168 281 (accept_3_2 100 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 168 281 (Polychromatic418967fa.accept_10_9_8_1_1_1331 99 168 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 168 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 98 168 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 168 281 (accept_3_2 97 168 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 168 281 (Polychromatic418967fa.accept_11_8_3_6_1_1855
  96 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 168 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 95 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 168 281 (accept_3_2 94 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 168 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 93 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 168 281 (Polychromatic418967fa.accept_13_1_12_8_1_1818 92 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 168 281 (accept_3_2 91 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 168 281 (Polychromatic418967fa.accept_23_21_7_5_1_12557 90 168
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 168 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 89 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 168 281 (accept_3_2 88 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 168 281 (Polychromatic418967fa.accept_13_9_12_8_1_570 87 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 168 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 86 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 168 281 (accept_3_2 85 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 168 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 84 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 168 281
  (Polychromatic418967fa.accept_10_3_8_1_1_182 83 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 168 281 (accept_3_2 82 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 168 281 (Polychromatic418967fa.accept_15_6_3_11_1_848 81 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 168 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 80 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 168 281 (accept_3_2 79 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 168 281 (Polychromatic418967fa.accept_20_18_8_1_1_10382 78 168 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 168 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 77 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 168 281 (accept_3_2 76 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 168 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 75 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 168 281 (Polychromatic418967fa.accept_11_8_3_6_1_1855 74 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 168 281 (accept_3_2 73 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 168 281 (Polychromatic418967fa.accept_13_7_12_8_1_199 72 168
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 168 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 71 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 168 281 (accept_3_2 70 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 168 281 (Polychromatic418967fa.accept_10_9_8_1_1_1331 69 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 168 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 68 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 168 281 (accept_3_2 67 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 168 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 66 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 168 281
  (Polychromatic418967fa.accept_16_1_8_9_1_3462 65 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 168 281 (accept_3_2 64 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 168 281 (Polychromatic418967fa.accept_10_3_8_1_1_182 63 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 168 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 62 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 168 281 (accept_3_2 61 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 168 281 (Polychromatic418967fa.accept_16_12_8_9_1_2583 60 168 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 168 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 59 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 168 281 (accept_3_2 58 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 168 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 57 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 168 281 (Polychromatic418967fa.accept_13_4_12_8_1_197 56 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 168 281 (accept_3_2 55 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 168 281 (Polychromatic418967fa.accept_25_4_18_6_1_15645 54 168
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 168 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 53 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 168 281 (accept_3_2 52 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 168 281 (Polychromatic418967fa.accept_15_6_3_11_1_848 51 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 168 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 50 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 168 281 (accept_3_2 49 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 168 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 48 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 168 281
  (Polychromatic418967fa.accept_16_15_8_9_1_2563 47 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 168 281 (accept_3_2 46 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 168 281 (Polychromatic418967fa.accept_25_20_18_6_1_12007 45 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 44 168 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 44 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 168 281 (accept_3_2 43 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 168 281 (Polychromatic418967fa.accept_11_9_3_6_1_797 42 168
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 168 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 41 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 168 281 (accept_3_2 40 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 168 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 39 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 168 281 (Polychromatic418967fa.accept_15_8_3_11_1_849 38 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 168 281 (accept_3_2 37 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 168 281 (Polychromatic418967fa.accept_13_10_12_8_1_2550 36 168
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 168 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 35 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 168 281 (accept_3_2 34 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 168 281 (Polychromatic418967fa.accept_10_3_8_1_1_182 33 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 168 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 32 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 168 281 (accept_3_2 31 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 168 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 30 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 168 281
  (Polychromatic418967fa.accept_10_9_8_1_1_1331 29 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 168 281 (accept_3_2 28 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 168 281 (Polychromatic418967fa.accept_13_1_12_8_1_1818 27 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 168 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 26 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 168 281 (accept_3_2 25 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 168 281 (Polychromatic418967fa.accept_17_7_15_9_1_9019 24 168 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 168 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 23 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 168 281 (accept_3_2 22 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 168 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 21 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 168 281 (Polychromatic418967fa.accept_11_9_3_6_1_797 20 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 168 281 (accept_3_2 19 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 168 281 (Polychromatic418967fa.accept_13_5_12_8_1_198 18 168
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 168 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 17 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 168 281 (accept_3_2 16 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 168 281 (Polychromatic418967fa.accept_16_15_8_9_1_2563 15 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 168 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 14 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 168 281 (accept_3_2 13 168 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 168 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 12 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 168 281
  (Polychromatic418967fa.accept_19_11_16_15_1_11951 11 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 168 281 (accept_3_2 10 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 168 281 (Polychromatic418967fa.accept_10_9_8_1_1_1331 9 168 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 168 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 8 168 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 168 281 (accept_3_2 7 168 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 168 281 (Polychromatic418967fa.accept_15_6_3_11_1_848
  6 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 168 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 5 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 168 281 (accept_3_2 4 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  168 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 3 168 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 168 281 (Polychromatic418967fa.accept_23_2_7_5_1_17268 2 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 168 281 (accept_3_2 1 168 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 168
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 115 167 281 (Eq.refl Bool.true) (allA_succ_of_accept 114 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2
  114 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 167 281
  (Polychromatic418967fa.accept_13_9_11_8_1_195 113 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 167 281 (accept_3_2 112 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 167 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 111 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 110 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 167 281 (accept_3_2 109 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 108 167 281 (Polychromatic418967fa.accept_13_4_11_8_1_1768 108 167 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 167 281
  (Polychromatic418967fa.accept_7_2_6_1_1_73 107 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 167 281 (accept_3_2 106 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 167 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 105 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 167 281 (Polychromatic418967fa.accept_10_4_7_1_1_471 104 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 167 281 (accept_3_2 103 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 167 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 167 281
  (Polychromatic418967fa.accept_13_10_11_8_1_1770 101 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 167 281 (accept_3_2 100 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 167 281 (Polychromatic418967fa.accept_15_9_2_11_1_2391 99 167 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 98 167 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 167 281 (accept_3_2 97 167 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 167 281 (Polychromatic418967fa.accept_7_5_6_1_1_407
  96 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 167 281
  (Polychromatic418967fa.accept_13_4_11_8_1_1768 95 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 167 281 (accept_3_2 94 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 167 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 93 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 167 281 (Polychromatic418967fa.accept_11_4_2_6_1_389 92 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 167 281 (accept_3_2 91 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 167 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 167 281
  (Polychromatic418967fa.accept_7_5_6_1_1_407 89 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 167 281 (accept_3_2 88 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 167 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 87 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 86 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 167 281 (accept_3_2 85 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 167 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 84 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 167 281
  (Polychromatic418967fa.accept_16_3_7_9_1_3474 83 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 167 281 (accept_3_2 82 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 167 281 (Polychromatic418967fa.accept_11_4_2_6_1_389 81 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 167 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 80 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 167 281 (accept_3_2 79 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 167 281
  (Polychromatic418967fa.accept_14_7_13_1_1_922 77 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 167 281 (accept_3_2 76 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 167 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 75 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 74 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 167 281 (accept_3_2 73 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 167 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 72 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 167 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 71 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 167 281 (accept_3_2 70 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 167 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 69 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 167 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 68 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 167 281 (accept_3_2 67 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 167 281
  (Polychromatic418967fa.accept_7_2_6_1_1_73 65 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 167 281 (accept_3_2 64 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 167 281 (Polychromatic418967fa.accept_14_7_13_1_1_922 63 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 167 281 (accept_3_2 61 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 167 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 60 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 167 281
  (Polychromatic418967fa.accept_11_4_2_6_1_389 59 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 167 281 (accept_3_2 58 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 167 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 57 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 167 281 (Polychromatic418967fa.accept_10_6_7_1_1_1297 56 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 167 281 (accept_3_2 55 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 167 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 167 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 53 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 167 281 (accept_3_2 52 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 167 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 51 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 167 281 (accept_3_2 49 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 167 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 48 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 167 281
  (Polychromatic418967fa.accept_7_5_6_1_1_407 47 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 167 281 (accept_3_2 46 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 167 281 (Polychromatic418967fa.accept_13_6_11_8_1_1111 45 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 167 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 44 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 167 281 (accept_3_2 43 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 167 281
  (Polychromatic418967fa.accept_22_19_13_17_1_9642 41 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 167 281 (accept_3_2 40 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 167 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 39 167 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 167 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 167 281 (accept_3_2 37 167 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 167 281 (Polychromatic418967fa.accept_10_6_7_1_1_1297
  36 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 167 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 35 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 167 281 (accept_3_2 34 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 167 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 33 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 167 281 (Polychromatic418967fa.accept_13_6_11_8_1_1111 32 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 167 281 (accept_3_2 31 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 167 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 167 281
  (Polychromatic418967fa.accept_13_3_11_8_1_1094 29 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 167 281 (accept_3_2 28 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 167 281 (Polychromatic418967fa.accept_13_1_11_8_1_2562 27 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 167 281 (accept_3_2 25 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 167 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 24 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 167 281
  (Polychromatic418967fa.accept_7_2_6_1_1_73 23 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 167 281 (accept_3_2 22 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 167 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 21 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 167 281 (Polychromatic418967fa.accept_15_5_2_11_1_1596 20 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 167 281 (accept_3_2 19 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 167 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 167 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 17 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 167 281 (accept_3_2 16 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 167 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 15 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 14 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 167 281 (accept_3_2 13 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 167 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 167 281
  (Polychromatic418967fa.accept_20_11_7_1_1_8874 11 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 167 281 (accept_3_2 10 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  167 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 9 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 167 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 8 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 167 281 (accept_3_2 7 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 167 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 167 281
  (Polychromatic418967fa.accept_7_5_6_1_1_407 5 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 167 281 (accept_3_2 4 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  167 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 3 167 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 167 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 167 281 (accept_3_2 1 167 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 167
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 116 166 281 (Eq.refl Bool.true) (allA_of_3_0 116 166 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 117 165 281 (Eq.refl Bool.true) (allA_succ_of_accept 116 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 116 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 165 281 (accept_3_2 115 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 165 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 114 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 165 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 113 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 165 281 (accept_3_2 112 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 165 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 111 165
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 110 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 165 281 (accept_3_2 109 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 165 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 108 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 165 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 107 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 165 281 (accept_3_2 106 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 165 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 105 165
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 104 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 165 281 (accept_3_2 103 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 165 281 (Polychromatic418967fa.accept_13_11_9_8_1_1125 102 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 101 165 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 101 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 165 281 (accept_3_2 100 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 165 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 99 165
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 98 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 165 281 (accept_3_2 97 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 165 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 96 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 165 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 95 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 165 281 (accept_3_2 94 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 165 281 (Polychromatic418967fa.accept_16_13_5_9_1_4682 93 165 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 92 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 165 281 (accept_3_2 91 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 165 281 (Polychromatic418967fa.accept_13_12_9_8_1_2595 90 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 165 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 89 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 165 281 (accept_3_2 88 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 165 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 87 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 86 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 165 281 (accept_3_2 85 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 165 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 84 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 165 281 (Polychromatic418967fa.accept_19_7_13_15_1_2407 83 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 165 281 (accept_3_2 82 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 165 281 (Polychromatic418967fa.accept_13_3_9_8_1_4202 81 165
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 80 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 165 281 (accept_3_2 79 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 165 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 78 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 165 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 77 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 165 281 (accept_3_2 76 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 165 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 75 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 74 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 165 281 (accept_3_2 73 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 165 281 (Polychromatic418967fa.accept_13_7_9_8_1_188 72 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 165 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 71 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 165 281 (accept_3_2 70 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 165 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 69 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 68 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 165 281 (accept_3_2 67 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 165 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 66 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 165 281 (Polychromatic418967fa.accept_16_1_5_9_1_1649 65 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 165 281 (accept_3_2 64 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 165 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 63 165
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 62 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 165 281 (accept_3_2 61 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 165 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 60 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 165 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 59 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 165 281 (accept_3_2 58 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 165 281 (Polychromatic418967fa.accept_21_15_18_8_1_6809 57 165 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 56 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 165 281 (accept_3_2 55 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 165 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 54 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 165 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 53 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 165 281 (accept_3_2 52 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 165 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 51 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 50 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 165 281 (accept_3_2 49 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 165 281 (Polychromatic418967fa.accept_17_14_12_9_1_2774 48 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 165 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 47 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 165 281 (accept_3_2 46 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 165 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 45 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 44 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 165 281 (accept_3_2 43 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 165 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 42 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 165 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 41 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 165 281 (accept_3_2 40 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 165 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 39 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 38 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 165 281 (accept_3_2 37 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 165 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 36 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 165 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 35 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 165 281 (accept_3_2 34 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 165 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 33 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 32 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 165 281 (accept_3_2 31 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 165 281 (Polychromatic418967fa.accept_13_4_9_8_1_1736 30 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 165 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 29 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 165 281 (accept_3_2 28 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 165 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 27 165
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 26 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 165 281 (accept_3_2 25 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 165 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 24 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 165 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 23 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 165 281 (accept_3_2 22 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 165 281 (Polychromatic418967fa.accept_17_4_12_9_1_6379 21 165 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 20 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 165 281 (accept_3_2 19 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 165 281 (Polychromatic418967fa.accept_14_4_11_1_1_940 18 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 165 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 17 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 165 281 (accept_3_2 16 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 165 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 15 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 14 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 165 281 (accept_3_2 13 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 165 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 12 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 165 281 (Polychromatic418967fa.accept_13_11_9_8_1_1125 11 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 165 281 (accept_3_2 10 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 165 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 9 165 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 8 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 165 281 (accept_3_2 7 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  165 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 6 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 165 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 5 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 165 281 (accept_3_2 4 165 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 165 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 3 165 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 165 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 2 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 165 281 (accept_3_2 1 165 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 165
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 118 164 281 (Eq.refl Bool.true) (allA_succ_of_accept 117 164 281
  (Polychromatic418967fa.accept_6_3_2_5_1_32 117 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 116 164 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 116 164 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 164 281 (accept_3_2 115 164 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 114 164 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 114 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 164 281
  (Polychromatic418967fa.accept_19_18_12_15_1_9288 113 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 112 164 281 (accept_3_2 112 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 111 164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 111 164 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 164 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 110 164
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 164 281 (accept_3_2 109 164
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 164 281
  (Polychromatic418967fa.accept_15_3_14_11_1_1579 108 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 164 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 107 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 164 281 (accept_3_2 106 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 105 164
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 164 281
  (Polychromatic418967fa.accept_11_5_10_6_1_793 104 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 164 281 (accept_3_2 103 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 164 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 102 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 164 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 101 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 164 281 (accept_3_2 100 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 99 164 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 164 281
  (Polychromatic418967fa.accept_12_2_8_5_1_408 98 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 164 281 (accept_3_2 97 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 164 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 96 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 164 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 95 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 164 281 (accept_3_2 94 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 164 281
  (Polychromatic418967fa.accept_16_12_4_9_1_4633 92 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 164 281 (accept_3_2 91 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 164 281 (Polychromatic418967fa.accept_20_10_4_1_1_8840 90 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 164 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 89 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 164 281 (accept_3_2 88 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 87 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 164 281
  (Polychromatic418967fa.accept_7_2_3_1_1_10 86 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 164 281 (accept_3_2 85 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 164 281 (Polychromatic418967fa.accept_19_8_12_15_1_3703 84 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 164 281 (Polychromatic418967fa.accept_19_7_12_15_1_13329 83 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 164 281 (accept_3_2 82 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 164 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 164 281
  (Polychromatic418967fa.accept_26_2_8_21_1_17267 80 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 164 281 (accept_3_2 79 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 164 281 (Polychromatic418967fa.accept_15_3_14_11_1_1579 78 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 164 281 (Polychromatic418967fa.accept_8_5_4_1_1_111
  77 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 164 281 (accept_3_2 76
  164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 164 281
  (Polychromatic418967fa.accept_6_3_2_5_1_32 75 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 164 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 74 164 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 164 281 (accept_3_2 73 164 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 164 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 72 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 164 281 (Polychromatic418967fa.accept_11_5_10_6_1_793
  71 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 164 281 (accept_3_2 70
  164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 164 281
  (Polychromatic418967fa.accept_6_3_2_5_1_32 69 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 164 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 68 164 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 164 281 (accept_3_2 67 164 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 164 281 (Polychromatic418967fa.accept_21_3_17_8_1_8402 66 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 164 281
  (Polychromatic418967fa.accept_7_2_3_1_1_10 65 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 164 281 (accept_3_2 64 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 63 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 164 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 62 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 164 281 (accept_3_2 61 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 164 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 60 164 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 164 281
  (Polychromatic418967fa.accept_16_11_4_9_1_851 59 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 164 281 (accept_3_2 58 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 164 281 (Polychromatic418967fa.accept_16_8_4_9_1_4666 56 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 164 281 (accept_3_2 55 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 164 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 54 164 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 164 281
  (Polychromatic418967fa.accept_7_4_3_1_1_87 53 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 164 281 (accept_3_2 52 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 51 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 164 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 50 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 164 281 (accept_3_2 49 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 164 281 (Polychromatic418967fa.accept_15_3_14_11_1_1579 48 164
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 164 281
  (Polychromatic418967fa.accept_7_5_3_1_1_424 47 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 164 281 (accept_3_2 46 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 164 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 44 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 164 281 (accept_3_2 43 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 164 281 (Polychromatic418967fa.accept_15_12_14_11_1_4375 42 164 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 164 281
  (Polychromatic418967fa.accept_19_3_12_15_1_568 41 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 164 281 (accept_3_2 40 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 39 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 164 281 (Polychromatic418967fa.accept_11_5_10_6_1_793 38 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 164 281 (accept_3_2 37 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 164 281 (Polychromatic418967fa.accept_17_2_11_9_1_1739 36 164
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 164 281
  (Polychromatic418967fa.accept_10_5_4_1_1_842 35 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 164 281 (accept_3_2 34 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 164 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 32 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 164 281 (accept_3_2 31 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 164 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 30 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 164 281
  (Polychromatic418967fa.accept_8_5_4_1_1_111 29 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 164 281 (accept_3_2 28 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 27 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 164 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 26 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 164 281 (accept_3_2 25 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 164 281 (Polychromatic418967fa.accept_16_8_4_9_1_4666 24 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 164 281
  (Polychromatic418967fa.accept_7_2_3_1_1_10 23 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 164 281 (accept_3_2 22 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 164 281 (Polychromatic418967fa.accept_17_3_11_9_1_5100 20 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 164 281 (accept_3_2 19 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 164 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 18 164 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 164 281
  (Polychromatic418967fa.accept_10_7_4_1_1_1319 17 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 164 281 (accept_3_2 16 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 15 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 164 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 14 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 164 281 (accept_3_2 13 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 164 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 12 164 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 164 281
  (Polychromatic418967fa.accept_7_4_3_1_1_87 11 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 164 281 (accept_3_2 10 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 164 281 (Polychromatic418967fa.accept_16_8_4_9_1_4666 8 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 164 281 (accept_3_2 7 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 164 281 (Polychromatic418967fa.accept_19_6_12_15_1_7895 6 164 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 164 281
  (Polychromatic418967fa.accept_7_5_3_1_1_424 5 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 164 281 (accept_3_2 4 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  164 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 3 164 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 164 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 2 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 164 281 (accept_3_2 1 164 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 164
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 119 163 281 (Eq.refl Bool.true) (allA_of_3_0 119 163 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 120 162 281 (Eq.refl Bool.true) (allA_succ_of_accept 119 162 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 119 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 162 281 (accept_3_2 118 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 162 281 (Polychromatic418967fa.accept_19_3_10_15_1_9241 117 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 116 162 281 (Polychromatic418967fa.accept_10_6_2_1_1_494 116 162 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 162 281 (accept_3_2 115 162 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 162 281
  (Polychromatic418967fa.accept_14_2_8_1_1_1647 114 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 162 281 (Polychromatic418967fa.accept_10_3_2_1_1_839 113 162 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 162 281 (accept_3_2 112 162 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 162 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 111 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 162 281
  (Polychromatic418967fa.accept_21_5_15_8_1_9935 110 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 162 281 (accept_3_2 109 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 108 162 281 (Polychromatic418967fa.accept_16_12_2_9_1_3461 108 162 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 162 281 (Polychromatic418967fa.accept_4_3_2_1_1_50
  107 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 162 281 (accept_3_2
  106 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 162 281
  (Polychromatic418967fa.accept_13_1_6_8_1_208 105 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 162 281 (Polychromatic418967fa.accept_15_14_12_11_1_1572 104 162 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 162 281 (accept_3_2 103 162 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 102 162 281 (Polychromatic418967fa.accept_11_3_8_6_1_788 102 162 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 162 281
  (Polychromatic418967fa.accept_19_6_10_15_1_10659 101 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 162 281 (accept_3_2 100 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 162 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 162 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 162 281 (Polychromatic418967fa.accept_15_8_12_11_1_1570 98 162
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 162 281 (accept_3_2 97 162
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 162 281
  (Polychromatic418967fa.accept_10_6_2_1_1_494 96 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 162 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 95 162 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 162 281 (accept_3_2 94 162 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 162 281 (Polychromatic418967fa.accept_10_3_2_1_1_839 93 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 162 281
  (Polychromatic418967fa.accept_13_1_6_8_1_208 92 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 162 281 (accept_3_2 91 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 162 281 (Polychromatic418967fa.accept_19_14_10_15_1_13366 90 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 89 162 281 (Polychromatic418967fa.accept_10_9_2_1_1_840 89 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 162 281 (accept_3_2 88 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 162 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 162 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 162 281
  (Polychromatic418967fa.accept_10_6_2_1_1_494 86 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 162 281 (accept_3_2 85 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 162 281 (Polychromatic418967fa.accept_24_12_18_17_1_12249 84 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 83 162 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 83 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 162 281 (accept_3_2 82 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 162 281 (Polychromatic418967fa.accept_16_1_2_9_1_1607 81 162
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 162 281
  (Polychromatic418967fa.accept_11_3_8_6_1_788 80 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 162 281 (accept_3_2 79 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 162 281 (Polychromatic418967fa.accept_23_9_1_5_1_17239 78 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 162 281 (Polychromatic418967fa.accept_14_7_8_1_1_1621 77 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 162 281 (accept_3_2 76 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 162 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 162 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 162 281
  (Polychromatic418967fa.accept_15_14_12_11_1_1572 74 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 162 281 (accept_3_2 73 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 162 281 (Polychromatic418967fa.accept_14_2_8_1_1_1647 72 162 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 162 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 162 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 162 281 (accept_3_2 70 162 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 162 281 (Polychromatic418967fa.accept_10_9_2_1_1_840
  69 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 162 281
  (Polychromatic418967fa.accept_15_8_12_11_1_1570 68 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 162 281 (accept_3_2 67 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 162 281 (Polychromatic418967fa.accept_10_6_2_1_1_494 66 162 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 162 281 (Polychromatic418967fa.accept_14_9_8_1_1_2381 65 162
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 162 281 (accept_3_2 64 162
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 162 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 162 281 (Polychromatic418967fa.accept_19_5_10_15_1_5076 62 162 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 162 281 (accept_3_2 61 162 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 162 281 (Polychromatic418967fa.accept_16_12_2_9_1_3461 60 162 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 162 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 162 281 (accept_3_2 58 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 162 281 (Polychromatic418967fa.accept_22_13_8_17_1_17266 57 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 56 162 281 (Polychromatic418967fa.accept_10_6_2_1_1_494 56 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 162 281 (accept_3_2 55 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 162 281 (Polychromatic418967fa.accept_13_2_6_8_1_1092 54 162
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 162 281
  (Polychromatic418967fa.accept_10_3_2_1_1_839 53 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 162 281 (accept_3_2 52 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 162 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 162 281 (Polychromatic418967fa.accept_13_11_6_8_1_1121 50 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 162 281 (accept_3_2 49 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 162 281 (Polychromatic418967fa.accept_21_6_15_8_1_9895 48 162
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 162 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 162 281 (accept_3_2 46 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 162 281 (Polychromatic418967fa.accept_21_3_15_8_1_12962 45 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 162 281 (Polychromatic418967fa.accept_14_2_8_1_1_1647 44 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 162 281 (accept_3_2 43 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 162 281 (Polychromatic418967fa.accept_19_4_10_15_1_9243 42 162
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 162 281
  (Polychromatic418967fa.accept_13_2_6_8_1_1092 41 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 162 281 (accept_3_2 40 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 162 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 162 281 (Polychromatic418967fa.accept_15_8_12_11_1_1570 38 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 162 281 (accept_3_2 37 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 162 281 (Polychromatic418967fa.accept_10_6_2_1_1_494 36 162
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 162 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 162 281 (accept_3_2 34 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 162 281 (Polychromatic418967fa.accept_10_3_2_1_1_839 33 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 162 281 (Polychromatic418967fa.accept_23_9_1_5_1_17239 32 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 162 281 (accept_3_2 31 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 162 281 (Polychromatic418967fa.accept_14_2_8_1_1_1647 30 162
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 162 281
  (Polychromatic418967fa.accept_10_9_2_1_1_840 29 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 162 281 (accept_3_2 28 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 162 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 162 281 (Polychromatic418967fa.accept_10_6_2_1_1_494 26 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 162 281 (accept_3_2 25 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 162 281 (Polychromatic418967fa.accept_13_11_6_8_1_1121 24 162
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 162 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 162 281 (accept_3_2 22 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 162 281 (Polychromatic418967fa.accept_14_7_8_1_1_1621 21 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 162 281 (Polychromatic418967fa.accept_23_20_1_5_1_17265 20 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 162 281 (accept_3_2 19 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 162 281 (Polychromatic418967fa.accept_21_18_15_8_1_8425 18 162
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 162 281
  (Polychromatic418967fa.accept_16_1_2_9_1_1607 17 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 162 281 (accept_3_2 16 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 162 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 162 281 (Polychromatic418967fa.accept_11_3_8_6_1_788 14 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 162 281 (accept_3_2 13 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 162 281 (Polychromatic418967fa.accept_16_12_2_9_1_3461 12 162
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 162 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 11 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 162 281 (accept_3_2 10 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  162 281 (Polychromatic418967fa.accept_10_9_2_1_1_840 9 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 162 281 (Polychromatic418967fa.accept_15_8_12_11_1_1570 8 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 162 281 (accept_3_2 7 162 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 162 281 (Polychromatic418967fa.accept_10_6_2_1_1_494 6 162 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 162 281
  (Polychromatic418967fa.accept_19_5_10_15_1_5076 5 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 162 281 (accept_3_2 4 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  162 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 162 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 162 281 (Polychromatic418967fa.accept_13_2_6_8_1_1092 2 162 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 162 281 (accept_3_2 1 162 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 162
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 121 161 281 (Eq.refl Bool.true) (allA_succ_of_accept 120 161 281
  (Polychromatic418967fa.accept_9_3_8_2_1_162 120 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 119 161 281 (Polychromatic418967fa.accept_19_5_9_15_1_9239 119 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 161 281 (accept_3_2 118 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 117 161 281 (Polychromatic418967fa.accept_16_5_1_9_1_4621 117 161 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 161 281
  (Polychromatic418967fa.accept_13_12_5_8_1_1101 116 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 115 161 281 (accept_3_2 115 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 114 161 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 114 161 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 161 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 113 161
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 161 281 (accept_3_2 112 161
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 161 281
  (Polychromatic418967fa.accept_9_3_8_2_1_162 111 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 161 281 (Polychromatic418967fa.accept_18_2_17_11_1_3178 110 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 161 281 (accept_3_2 109 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 108 161 281 (Polychromatic418967fa.accept_17_6_8_9_1_1771 108 161 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 161 281
  (Polychromatic418967fa.accept_13_3_5_8_1_1099 107 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 161 281 (accept_3_2 106 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 161 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 105 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 161 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 104 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 161 281 (accept_3_2 103 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 161 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 102 161
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 161 281
  (Polychromatic418967fa.accept_13_10_5_8_1_2555 101 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 161 281 (accept_3_2 100 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 161 281 (Polychromatic418967fa.accept_19_4_9_15_1_6405 99 161 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 161 281 (Polychromatic418967fa.accept_16_2_1_9_1_2577 98 161
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 161 281 (accept_3_2 97 161
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 161 281
  (Polychromatic418967fa.accept_9_6_8_2_1_410 96 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 161 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 95 161 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 161 281 (accept_3_2 94 161 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 161 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 93 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 161 281 (Polychromatic418967fa.accept_13_1_5_8_1_207
  92 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 161 281 (accept_3_2 91
  161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 161 281
  (Polychromatic418967fa.accept_13_12_5_8_1_1101 90 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 161 281 (Polychromatic418967fa.accept_11_1_7_6_1_378 89 161 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 161 281 (accept_3_2 88 161 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 161 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 87 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 161 281 (Polychromatic418967fa.accept_9_5_8_2_1_409
  86 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 161 281 (accept_3_2 85
  161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 161 281
  (Polychromatic418967fa.accept_9_3_8_2_1_162 84 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 161 281 (Polychromatic418967fa.accept_14_13_7_1_1_1618 83 161 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 161 281 (accept_3_2 82 161 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 161 281 (Polychromatic418967fa.accept_13_3_5_8_1_1099 81 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 161 281
  (Polychromatic418967fa.accept_19_4_9_15_1_6405 80 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 161 281 (accept_3_2 79 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 161 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 78 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 161 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 77 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 161 281 (accept_3_2 76 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 161 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 75 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 161 281
  (Polychromatic418967fa.accept_16_10_1_9_1_4622 74 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 161 281 (accept_3_2 73 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 161 281 (Polychromatic418967fa.accept_16_8_1_9_1_847 72 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 161 281 (Polychromatic418967fa.accept_25_21_11_6_1_17264 71 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 161 281 (accept_3_2 70 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 161 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 69 161 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 161 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 68 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 161 281 (accept_3_2 67 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 161 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 66 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 161 281 (Polychromatic418967fa.accept_21_2_14_8_1_6834 65 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 161 281 (accept_3_2 64 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 161 281 (Polychromatic418967fa.accept_19_6_9_15_1_3694 63 161
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 161 281
  (Polychromatic418967fa.accept_13_10_5_8_1_2555 62 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 161 281 (accept_3_2 61 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 161 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 60 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 161 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 59 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 161 281 (accept_3_2 58 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 161 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 57 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 161 281
  (Polychromatic418967fa.accept_11_1_7_6_1_378 56 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 161 281 (accept_3_2 55 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 161 281 (Polychromatic418967fa.accept_21_12_14_8_1_5258 54 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 161 281 (Polychromatic418967fa.accept_13_1_5_8_1_207 53 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 161 281 (accept_3_2 52 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 161 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 51 161 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 161 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 50 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 161 281 (accept_3_2 49 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 161 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 48 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 161 281 (Polychromatic418967fa.accept_21_5_14_8_1_6818 47 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 161 281 (accept_3_2 46 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 161 281 (Polychromatic418967fa.accept_11_1_7_6_1_378 45 161
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 161 281
  (Polychromatic418967fa.accept_19_6_9_15_1_3694 44 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 161 281 (accept_3_2 43 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 161 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 42 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 161 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 41 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 161 281 (accept_3_2 40 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 161 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 39 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 161 281
  (Polychromatic418967fa.accept_13_12_5_8_1_1101 38 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 161 281 (accept_3_2 37 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 161 281 (Polychromatic418967fa.accept_13_10_5_8_1_2555 36 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 161 281 (Polychromatic418967fa.accept_17_1_8_9_1_1810 35 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 161 281 (accept_3_2 34 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 161 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 33 161 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 161 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 32 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 161 281 (accept_3_2 31 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 161 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 30 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 161 281 (Polychromatic418967fa.accept_13_3_5_8_1_1099 29 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 161 281 (accept_3_2 28 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 161 281 (Polychromatic418967fa.accept_13_1_5_8_1_207 27 161
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 161 281
  (Polychromatic418967fa.accept_16_10_1_9_1_4622 26 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 161 281 (accept_3_2 25 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 161 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 24 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 161 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 23 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 161 281 (accept_3_2 22 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 161 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 21 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 161 281
  (Polychromatic418967fa.accept_14_6_7_1_1_78 20 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 161 281 (accept_3_2 19 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 161 281 (Polychromatic418967fa.accept_16_2_1_9_1_2577 18 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 161 281 (Polychromatic418967fa.accept_21_17_14_8_1_11452 17 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 161 281 (accept_3_2 16 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 161 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 15 161 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 161 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 14 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 161 281 (accept_3_2 13 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 161 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 12 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 161 281 (Polychromatic418967fa.accept_17_11_8_9_1_8919 11 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 161 281 (accept_3_2 10 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 161 281 (Polychromatic418967fa.accept_27_9_26_11_1_17263 9 161
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 161 281
  (Polychromatic418967fa.accept_14_8_7_1_1_1615 8 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 161 281 (accept_3_2 7 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  161 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 6 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 161 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 5 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 161 281 (accept_3_2 4 161 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 161 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 3 161 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 161 281
  (Polychromatic418967fa.accept_16_2_1_9_1_2577 2 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 161 281 (accept_3_2 1 161 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 161
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 122 160 281 (Eq.refl Bool.true) (allA_of_3_0 122 160 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 123 159 281 (Eq.refl Bool.true) (allA_succ_of_accept 122 159 281 (Polychromatic418967fa.accept_4_2_3_1_1_2
  122 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 159 281 (accept_3_2
  121 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 159 281
  (Polychromatic418967fa.accept_9_3_6_2_1_160 120 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 119 159 281 (Polychromatic418967fa.accept_21_14_12_8_1_6833 119 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 159 281 (accept_3_2 118 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 117 159 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 117 159 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 159 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 116 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 159 281 (accept_3_2 115 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 159 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 114 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 159 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 113 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 159 281 (accept_3_2 112 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 159 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 111 159
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 159 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 110 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 159 281 (accept_3_2 109 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 159 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 108 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 159 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 107 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 159 281 (accept_3_2 106 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 159 281 (Polychromatic418967fa.accept_10_5_9_1_1_187 105 159
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 159 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 104 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 159 281 (accept_3_2 103 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 159 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 159 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 101 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 159 281 (accept_3_2 100 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 159 281 (Polychromatic418967fa.accept_18_9_15_11_1_5693 99 159
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 159 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 98 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 159 281 (accept_3_2 97 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 159 281 (Polychromatic418967fa.accept_13_5_3_8_1_1117 96 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 159 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 95 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 159 281 (accept_3_2 94 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 159 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 93 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 159 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 92 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 159 281 (accept_3_2 91 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 159 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 159 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 89 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 159 281 (accept_3_2 88 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 159 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 87 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 159 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 86 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 159 281 (accept_3_2 85 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 159 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 84 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 159 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 83 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 159 281 (accept_3_2 82 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 159 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 81 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 159 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 80 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 159 281 (accept_3_2 79 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 159 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 159 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 77 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 159 281 (accept_3_2 76 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 159 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 75 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 159 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 159 281 (accept_3_2 73 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 159 281 (Polychromatic418967fa.accept_10_2_9_1_1_185 72 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 159 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 71 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 159 281 (accept_3_2 70 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 159 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 69 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 159 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 68 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 159 281 (accept_3_2 67 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 159 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 159 281 (Polychromatic418967fa.accept_10_5_9_1_1_187 65 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 159 281 (accept_3_2 64 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 159 281 (Polychromatic418967fa.accept_13_11_3_8_1_1786 63 159
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 159 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 159 281 (accept_3_2 61 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 159 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 60 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 159 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 59 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 159 281 (accept_3_2 58 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 159 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 57 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 159 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 56 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 159 281 (accept_3_2 55 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 159 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 159 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 53 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 159 281 (accept_3_2 52 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 159 281 (Polychromatic418967fa.accept_15_6_9_11_1_858 51 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 159 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 159 281 (accept_3_2 49 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 159 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 48 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 159 281 (Polychromatic418967fa.accept_15_2_9_11_1_1551 47 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 159 281 (accept_3_2 46 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 159 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 45 159 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 159 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 44 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 159 281 (accept_3_2 43 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 159 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 159 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 41 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 159 281 (accept_3_2 40 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 159 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 39 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 159 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 159 281 (accept_3_2 37 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 159 281 (Polychromatic418967fa.accept_15_6_9_11_1_858 36 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 159 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 35 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 159 281 (accept_3_2 34 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 159 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 33 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 159 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 32 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 159 281 (accept_3_2 31 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 159 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 159 281 (Polychromatic418967fa.accept_25_4_9_6_1_4703 29 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 159 281 (accept_3_2 28 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 159 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 27 159 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 159 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 159 281 (accept_3_2 25 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 159 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 24 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 159 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 23 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 159 281 (accept_3_2 22 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 159 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 21 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 159 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 20 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 159 281 (accept_3_2 19 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 159 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 159 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 17 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 159 281 (accept_3_2 16 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 159 281 (Polychromatic418967fa.accept_10_5_9_1_1_187 15 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 159 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 159 281 (accept_3_2 13 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 159 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 12 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 159 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 11 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 159 281 (accept_3_2 10 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 159 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 9 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 159 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 8 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 159 281 (accept_3_2 7 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  159 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 159 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 5 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 159 281 (accept_3_2 4 159 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 159 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 3 159 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 159 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 159 281 (accept_3_2 1 159 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 159
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 124 158 281 (Eq.refl Bool.true) (allA_succ_of_accept 123 158 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 123 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 122 158 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 122 158 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 158 281 (accept_3_2 121 158 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 120 158 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 120 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 158 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 119 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 158 281 (accept_3_2 118 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 158 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 117 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 158 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 116 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 158 281 (accept_3_2 115 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 158 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 114 158
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 158 281
  (Polychromatic418967fa.accept_10_3_8_1_1_182 113 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 158 281 (accept_3_2 112 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 111 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 158 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 110 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 158 281 (accept_3_2 109 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 158 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 108 158
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 158 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 107 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 158 281 (accept_3_2 106 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 158 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 105 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 158 281 (Polychromatic418967fa.accept_12_8_2_5_1_844 104 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 158 281 (accept_3_2 103 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 158 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 102 158
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 158 281
  (Polychromatic418967fa.accept_7_3_4_1_1_71 101 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 158 281 (accept_3_2 100 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 158 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 98 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 158 281 (accept_3_2 97 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 158 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 96 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 158 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 95 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 158 281 (accept_3_2 94 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 158 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 158 281 (Polychromatic418967fa.accept_12_8_2_5_1_844 92 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 158 281 (accept_3_2 91 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 158 281 (Polychromatic418967fa.accept_11_2_4_6_1_2412 90 158
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 158 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 89 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 158 281 (accept_3_2 88 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 158 281 (Polychromatic418967fa.accept_19_10_6_15_1_6444 86 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 158 281 (accept_3_2 85 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 158 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 84 158 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 158 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 83 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 158 281 (accept_3_2 82 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 158 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 158 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 80 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 158 281 (accept_3_2 79 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 158 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 78 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 158 281
  (Polychromatic418967fa.accept_18_5_14_11_1_2073 77 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 158 281 (accept_3_2 76 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 75 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 158 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 158 281 (Polychromatic418967fa.accept_18_2_14_11_1_3139 74 158
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 158 281 (accept_3_2 73 158
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 158 281
  (Polychromatic418967fa.accept_13_7_2_8_1_1746 72 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 158 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 158 281 (accept_3_2 70 158 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 158 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 158 281 (Polychromatic418967fa.accept_7_5_4_1_1_412
  68 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 158 281 (accept_3_2 67
  158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 158 281
  (Polychromatic418967fa.accept_7_3_4_1_1_71 66 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 158 281 (Polychromatic418967fa.accept_15_5_8_11_1_2350 65 158 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 158 281 (accept_3_2 64 158 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 158 281 (Polychromatic418967fa.accept_9_8_5_2_1_422
  62 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 158 281 (accept_3_2 61
  158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 158 281
  (Polychromatic418967fa.accept_9_6_5_2_1_421 60 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 158 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 158 281 (accept_3_2 58 158 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 158 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 158 281 (Polychromatic418967fa.accept_12_8_2_5_1_844
  56 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 158 281 (accept_3_2 55
  158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 158 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 54 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 158 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 53 158 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 158 281 (accept_3_2 52 158 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 158 281
  (Polychromatic418967fa.accept_15_5_8_11_1_2350 50 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 158 281 (accept_3_2 49 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 158 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 48 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 158 281 (accept_3_2 46 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 158 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 158 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 44 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 158 281 (accept_3_2 43 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 158 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 42 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 158 281 (Polychromatic418967fa.accept_17_7_5_9_1_7763 41 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 158 281 (accept_3_2 40 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 158 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 158 281
  (Polychromatic418967fa.accept_7_3_4_1_1_71 38 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 158 281 (accept_3_2 37 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 158 281 (Polychromatic418967fa.accept_13_10_2_8_1_2603 36 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 158 281 (accept_3_2 34 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 158 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 158 281
  (Polychromatic418967fa.accept_12_8_2_5_1_844 32 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 158 281 (accept_3_2 31 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 158 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 30 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 158 281 (Polychromatic418967fa.accept_10_9_8_1_1_1331 29 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 158 281 (accept_3_2 28 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 158 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 158 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 26 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 158 281 (accept_3_2 25 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 158 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 24 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 23 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 158 281 (accept_3_2 22 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 158 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 158 281
  (Polychromatic418967fa.accept_12_8_2_5_1_844 20 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 158 281 (accept_3_2 19 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 158 281 (Polychromatic418967fa.accept_15_3_8_11_1_4386 18 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 158 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 17 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 158 281 (accept_3_2 16 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 158 281
  (Polychromatic418967fa.accept_17_14_5_9_1_7766 14 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 158 281 (accept_3_2 13 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 158 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 12 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 158 281 (accept_3_2 10 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 158 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 158 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 8 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 158 281 (accept_3_2 7 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  158 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 6 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 158 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 5 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 158 281 (accept_3_2 4 158 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 158 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 158 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 158 281
  (Polychromatic418967fa.accept_11_2_4_6_1_2412 2 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 158 281 (accept_3_2 1 158 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 158
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 125 157 281 (Eq.refl Bool.true) (allA_of_3_0 125 157 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 126 156 281 (Eq.refl Bool.true) (allA_succ_of_accept 125 156 281
  (Polychromatic418967fa.accept_7_6_2_1_1_214 125 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 156 281 (accept_3_2 124 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 156 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 123 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 156 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 122 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 156 281 (accept_3_2 121 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 156 281 (Polychromatic418967fa.accept_14_8_2_1_1_1652 120 156
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 156 281
  (Polychromatic418967fa.accept_19_5_4_15_1_2512 119 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 118 156 281 (accept_3_2 118 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 117 156 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 117 156 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 156 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 116 156
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 156 281 (accept_3_2 115 156
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 156 281
  (Polychromatic418967fa.accept_9_6_3_2_1_431 114 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 156 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 113 156 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 156 281 (accept_3_2 112 156 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 156 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 111 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 156 281
  (Polychromatic418967fa.accept_15_5_6_11_1_854 110 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 156 281 (accept_3_2 109 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 156 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 108 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 156 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 107 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 156 281 (accept_3_2 106 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 156 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 105 156
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 156 281
  (Polychromatic418967fa.accept_7_6_2_1_1_214 104 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 156 281 (accept_3_2 103 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 156 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 102 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 156 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 101 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 156 281 (accept_3_2 100 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 156 281 (Polychromatic418967fa.accept_15_9_6_11_1_1586 99 156
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 156 281
  (Polychromatic418967fa.accept_9_8_3_2_1_417 98 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 156 281 (accept_3_2 97 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 156 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 96 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 156 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 95 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 156 281 (accept_3_2 94 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 156 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 93 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 156 281
  (Polychromatic418967fa.accept_10_2_6_1_1_1296 92 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 156 281 (accept_3_2 91 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 156 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 90 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 156 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 89 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 156 281 (accept_3_2 88 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 156 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 87 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 156 281
  (Polychromatic418967fa.accept_9_5_3_2_1_171 86 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 156 281 (accept_3_2 85 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 156 281 (Polychromatic418967fa.accept_15_9_6_11_1_1586 84 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 156 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 83 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 156 281 (accept_3_2 82 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 156 281 (Polychromatic418967fa.accept_11_4_2_6_1_389 81 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 156 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 80 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 156 281 (accept_3_2 79 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 156 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 78 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 156 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 77 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 156 281 (accept_3_2 76 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 156 281 (Polychromatic418967fa.accept_10_5_6_1_1_836 75 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 156 281
  (Polychromatic418967fa.accept_17_6_3_9_1_7739 74 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 156 281 (accept_3_2 73 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 156 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 72 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 156 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 71 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 156 281 (accept_3_2 70 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 156 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 69 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 156 281
  (Polychromatic418967fa.accept_9_5_3_2_1_171 68 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 156 281 (accept_3_2 67 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 156 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 66 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 156 281 (Polychromatic418967fa.accept_10_5_6_1_1_836 65 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 156 281 (accept_3_2 64 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 156 281 (Polychromatic418967fa.accept_15_3_6_11_1_855 63 156
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 156 281
  (Polychromatic418967fa.accept_7_6_2_1_1_214 62 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 156 281 (accept_3_2 61 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 156 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 60 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 156 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 59 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 156 281 (accept_3_2 58 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 156 281 (Polychromatic418967fa.accept_10_7_6_1_1_486 57 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 156 281
  (Polychromatic418967fa.accept_16_8_12_9_1_2569 56 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 156 281 (accept_3_2 55 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 156 281 (Polychromatic418967fa.accept_15_9_6_11_1_1586 54 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 156 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 53 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 156 281 (accept_3_2 52 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 156 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 51 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 156 281
  (Polychromatic418967fa.accept_9_5_3_2_1_171 50 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 156 281 (accept_3_2 49 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 156 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 48 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 156 281 (Polychromatic418967fa.accept_10_7_6_1_1_486 47 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 156 281 (accept_3_2 46 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 156 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 45 156 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 156 281
  (Polychromatic418967fa.accept_9_8_3_2_1_417 44 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 156 281 (accept_3_2 43 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 156 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 42 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 156 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 41 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 156 281 (accept_3_2 40 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 156 281 (Polychromatic418967fa.accept_15_9_6_11_1_1586 39 156 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 156 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 38 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 156 281 (accept_3_2 37 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 156 281 (Polychromatic418967fa.accept_14_8_2_1_1_1652 36 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 156 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 35 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 156 281 (accept_3_2 34 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 156 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 33 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 156 281
  (Polychromatic418967fa.accept_9_5_3_2_1_171 32 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 156 281 (accept_3_2 31 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 156 281 (Polychromatic418967fa.accept_19_11_4_15_1_5052 30 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 156 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 29 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 156 281 (accept_3_2 28 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 156 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 27 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 156 281
  (Polychromatic418967fa.accept_9_8_3_2_1_417 26 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 156 281 (accept_3_2 25 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 156 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 24 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 156 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 23 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 156 281 (accept_3_2 22 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 156 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 21 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 156 281
  (Polychromatic418967fa.accept_7_6_2_1_1_214 20 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 156 281 (accept_3_2 19 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 156 281 (Polychromatic418967fa.accept_15_3_6_11_1_855 18 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 156 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 17 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 156 281 (accept_3_2 16 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 156 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 15 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 156 281
  (Polychromatic418967fa.accept_9_5_3_2_1_171 14 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 156 281 (accept_3_2 13 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 156 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 12 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 156 281 (Polychromatic418967fa.accept_17_11_3_9_1_6387 11 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 156 281 (accept_3_2 10 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 156 281 (Polychromatic418967fa.accept_15_9_6_11_1_1586 9 156
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 156 281
  (Polychromatic418967fa.accept_9_8_3_2_1_417 8 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 156 281 (accept_3_2 7 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  156 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 6 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 156 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 5 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 156 281 (accept_3_2 4 156 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 156 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 3 156 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 156 281
  (Polychromatic418967fa.accept_10_2_6_1_1_1296 2 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 156 281 (accept_3_2 1 156 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 156
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 127 155 281 (Eq.refl Bool.true) (allA_succ_of_accept 126 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2
  126 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 155 281
  (Polychromatic418967fa.accept_20_5_15_1_1_7278 125 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 124 155 281 (accept_3_2 124 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 123 155 281 (Polychromatic418967fa.accept_17_4_2_9_1_3896 123 155 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2
  122 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 155 281 (accept_3_2
  121 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 155 281
  (Polychromatic418967fa.accept_26_16_25_21_1_17262 120 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 119 155 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 119 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 155 281 (accept_3_2 118 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 155 281 (Polychromatic418967fa.accept_11_7_1_6_1_1281 117 155
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 155 281
  (Polychromatic418967fa.accept_10_6_5_1_1_482 116 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 155 281 (accept_3_2 115 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 114 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 155 281 (Polychromatic418967fa.accept_13_9_12_8_1_570 113 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 155 281 (accept_3_2 112 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 155 281 (Polychromatic418967fa.accept_13_7_12_8_1_199 111 155
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 155 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 110 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 155 281 (accept_3_2 109 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 155 281 (Polychromatic418967fa.accept_13_4_12_8_1_197 108 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 155 281 (Polychromatic418967fa.accept_15_2_5_11_1_1563 107 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 155 281 (accept_3_2 106 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 155 281 (Polychromatic418967fa.accept_13_1_12_8_1_1818 105
  155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 155 281
  (Polychromatic418967fa.accept_10_4_5_1_1_497 104 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 155 281 (accept_3_2 103 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 155 281 (Polychromatic418967fa.accept_13_10_12_8_1_2550 101 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 155 281 (accept_3_2 100 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 155 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 99 155
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 155 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 98 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 155 281 (accept_3_2 97 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 155 281 (Polychromatic418967fa.accept_10_6_5_1_1_482 96 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 155 281 (Polychromatic418967fa.accept_11_7_1_6_1_1281 95 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 155 281 (accept_3_2 94 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 155 281 (Polychromatic418967fa.accept_11_5_1_6_1_774 93 155
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 155 281
  (Polychromatic418967fa.accept_13_1_12_8_1_1818 92 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 155 281 (accept_3_2 91 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 155 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 89 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 155 281 (accept_3_2 88 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 155 281 (Polychromatic418967fa.accept_13_9_12_8_1_570 87 155
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 155 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 86 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 155 281 (accept_3_2 85 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 155 281 (Polychromatic418967fa.accept_10_4_5_1_1_497 84 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 155 281 (Polychromatic418967fa.accept_13_5_12_8_1_198 83 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 155 281 (accept_3_2 82 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 155 281 (Polychromatic418967fa.accept_15_6_5_11_1_2378 81 155
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 155 281
  (Polychromatic418967fa.accept_23_11_17_5_1_15741 80 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 155 281 (accept_3_2 79 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 155 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 155 281 (Polychromatic418967fa.accept_15_2_5_11_1_1563 77 155
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 155 281 (accept_3_2 76 155
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 155 281
  (Polychromatic418967fa.accept_13_10_12_8_1_2550 75 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 74 155 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 155 281 (accept_3_2 73 155 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 155 281 (Polychromatic418967fa.accept_13_7_12_8_1_199 72 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 155 281
  (Polychromatic418967fa.accept_11_5_1_6_1_774 71 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 155 281 (accept_3_2 70 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 155 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 69 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 155 281 (Polychromatic418967fa.accept_15_8_5_11_1_2358 68 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 155 281 (accept_3_2 67 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 155 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 155 281
  (Polychromatic418967fa.accept_19_8_3_15_1_2510 65 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 155 281 (accept_3_2 64 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 155 281 (Polychromatic418967fa.accept_27_9_20_11_1_5703 63 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 155 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 155 281 (accept_3_2 61 155 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 155 281 (Polychromatic418967fa.accept_11_5_1_6_1_774 60 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 155 281
  (Polychromatic418967fa.accept_10_9_5_1_1_1325 59 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 155 281 (accept_3_2 58 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 155 281 (Polychromatic418967fa.accept_13_5_12_8_1_198 57 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 155 281 (Polychromatic418967fa.accept_10_6_5_1_1_482 56 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 155 281 (accept_3_2 55 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 155 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 155 281
  (Polychromatic418967fa.accept_13_1_12_8_1_1818 53 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 155 281 (accept_3_2 52 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 155 281 (Polychromatic418967fa.accept_11_7_1_6_1_1281 51 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 155 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 155 281 (accept_3_2 49 155 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 155 281 (Polychromatic418967fa.accept_13_9_12_8_1_570 48 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 155 281
  (Polychromatic418967fa.accept_15_2_5_11_1_1563 47 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 155 281 (accept_3_2 46 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 155 281 (Polychromatic418967fa.accept_17_11_2_9_1_6358 45 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 155 281 (Polychromatic418967fa.accept_10_4_5_1_1_497 44 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 155 281 (accept_3_2 43 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 155 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 155 281
  (Polychromatic418967fa.accept_17_7_2_9_1_6396 41 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 155 281 (accept_3_2 40 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 155 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 39 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 155 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 155 281 (accept_3_2 37 155 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 155 281 (Polychromatic418967fa.accept_10_6_5_1_1_482 36 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 155 281
  (Polychromatic418967fa.accept_13_9_12_8_1_570 35 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 155 281 (accept_3_2 34 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 155 281 (Polychromatic418967fa.accept_13_7_12_8_1_199 33 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 155 281 (Polychromatic418967fa.accept_15_2_5_11_1_1563 32 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 155 281 (accept_3_2 31 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 155 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 155 281
  (Polychromatic418967fa.accept_10_9_5_1_1_1325 29 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 155 281 (accept_3_2 28 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 155 281 (Polychromatic418967fa.accept_11_5_1_6_1_774 27 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 155 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 155 281 (accept_3_2 25 155 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 155 281 (Polychromatic418967fa.accept_10_4_5_1_1_497 24 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 155 281
  (Polychromatic418967fa.accept_13_10_12_8_1_2550 23 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 155 281 (accept_3_2 22 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 155 281 (Polychromatic418967fa.accept_15_6_5_11_1_2378 21 155 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 155 281 (Polychromatic418967fa.accept_13_7_12_8_1_199 20 155
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 155 281 (accept_3_2 19 155
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2
  18 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 155 281
  (Polychromatic418967fa.accept_13_4_12_8_1_197 17 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 155 281 (accept_3_2 16 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 155 281 (Polychromatic418967fa.accept_25_15_5_6_1_13797 15 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 14 155 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 155 281 (accept_3_2 13 155 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 155 281 (Polychromatic418967fa.accept_19_12_3_15_1_9234 12 155 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 155 281
  (Polychromatic418967fa.accept_17_11_2_9_1_6358 11 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 155 281 (accept_3_2 10 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  155 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 9 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 155 281 (Polychromatic418967fa.accept_15_8_5_11_1_2358 8 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 155 281 (accept_3_2 7 155 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 155 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 155 281
  (Polychromatic418967fa.accept_11_5_1_6_1_774 5 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 155 281 (accept_3_2 4 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  155 281 (Polychromatic418967fa.accept_24_3_11_17_1_10650 3 155 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 155 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 155 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 155 281 (accept_3_2 1 155 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 155
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 128 154 281 (Eq.refl Bool.true) (allA_of_3_0 128 154 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 129 153 281 (Eq.refl Bool.true) (allA_succ_of_accept 128 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 128 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 127 153 281 (accept_3_2 127 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  126 153 281 (Polychromatic418967fa.accept_11_5_10_6_1_793 126 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 125 153 281 (Polychromatic418967fa.accept_19_11_1_15_1_9263 125 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 153 281 (accept_3_2 124 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 123 153 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 123 153
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 122 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 121 153 281 (accept_3_2 121 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  120 153 281 (Polychromatic418967fa.accept_18_12_9_11_1_4370 120 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 119 153 281 (Polychromatic418967fa.accept_13_2_10_8_1_1126 119 153 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 153 281 (accept_3_2 118 153 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 153 281 (Polychromatic418967fa.accept_7_5_6_1_1_407
  117 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 116 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 153 281 (accept_3_2 115 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 153 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 114 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 153 281 (Polychromatic418967fa.accept_15_8_3_11_1_849 113 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 153 281 (accept_3_2 112 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 153 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 111 153
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 110 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 153 281 (accept_3_2 109 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 153 281 (Polychromatic418967fa.accept_10_8_3_1_1_1316 108 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 153 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 107 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 153 281 (accept_3_2 106 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 153 281 (Polychromatic418967fa.accept_14_7_13_1_1_922 105 153
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 104 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 153 281 (accept_3_2 103 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 153 281 (Polychromatic418967fa.accept_10_2_3_1_1_481 102 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 153 281 (Polychromatic418967fa.accept_22_13_21_17_1_12690 101 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 153 281 (accept_3_2 100 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 153 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 99 153
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 98 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 153 281 (accept_3_2 97 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 153 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 96 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 153 281 (Polychromatic418967fa.accept_13_4_10_8_1_1817 95 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 153 281 (accept_3_2 94 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 153 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 93 153 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 92 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 153 281 (accept_3_2 91 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 153 281 (Polychromatic418967fa.accept_13_12_10_8_1_3343 90 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 153 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 89 153 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 153 281 (accept_3_2 88 153 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 153 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 87 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 86 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 153 281 (accept_3_2 85 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 153 281 (Polychromatic418967fa.accept_18_12_9_11_1_4370 84 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 153 281 (Polychromatic418967fa.accept_13_5_10_8_1_1127 83 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 153 281 (accept_3_2 82 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 153 281 (Polychromatic418967fa.accept_15_6_3_11_1_848 81 153
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 80 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 153 281 (accept_3_2 79 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 153 281 (Polychromatic418967fa.accept_10_8_3_1_1_1316 78 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 153 281 (Polychromatic418967fa.accept_13_12_10_8_1_3343 77 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 153 281 (accept_3_2 76 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 153 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 75 153 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 74 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 153 281 (accept_3_2 73 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 153 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 72 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 153 281 (Polychromatic418967fa.accept_11_5_10_6_1_793 71 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 153 281 (accept_3_2 70 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 153 281 (Polychromatic418967fa.accept_13_4_10_8_1_1817 69 153
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 68 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 153 281 (accept_3_2 67 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 153 281 (Polychromatic418967fa.accept_15_6_3_11_1_848 66 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 153 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 65 153 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 153 281 (accept_3_2 64 153 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 153 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 63 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 62 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 153 281 (accept_3_2 61 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 153 281 (Polychromatic418967fa.accept_11_5_10_6_1_793 60 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 153 281 (Polychromatic418967fa.accept_13_7_10_8_1_567 59 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 153 281 (accept_3_2 58 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 153 281 (Polychromatic418967fa.accept_13_5_10_8_1_1127 57 153
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 56 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 153 281 (accept_3_2 55 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 153 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 54 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 153 281 (Polychromatic418967fa.accept_15_8_3_11_1_849 53 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 153 281 (accept_3_2 52 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 153 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 51 153 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 50 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 153 281 (accept_3_2 49 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 153 281 (Polychromatic418967fa.accept_10_8_3_1_1_1316 48 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 153 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 47 153 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 153 281 (accept_3_2 46 153 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 153 281 (Polychromatic418967fa.accept_21_3_6_8_1_11449 45 153 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 44 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 153 281 (accept_3_2 43 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 153 281 (Polychromatic418967fa.accept_10_2_3_1_1_481 42 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 153 281 (Polychromatic418967fa.accept_13_2_10_8_1_1126 41 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 153 281 (accept_3_2 40 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 153 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 39 153
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 38 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 153 281 (accept_3_2 37 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 153 281 (Polychromatic418967fa.accept_15_6_3_11_1_848 36 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 153 281 (Polychromatic418967fa.accept_14_7_13_1_1_922 35 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 153 281 (accept_3_2 34 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 153 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 33 153 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 32 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 153 281 (accept_3_2 31 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 153 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 30 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 153 281 (Polychromatic418967fa.accept_15_14_3_11_1_850 29 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 153 281 (accept_3_2 28 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 153 281 (Polychromatic418967fa.accept_11_5_10_6_1_793 27 153
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 26 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 153 281 (accept_3_2 25 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 153 281 (Polychromatic418967fa.accept_13_11_10_8_1_1804 24 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 153 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 23 153 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 153 281 (accept_3_2 22 153 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 153 281 (Polychromatic418967fa.accept_14_7_13_1_1_922 21 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 20 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 153 281 (accept_3_2 19 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 153 281 (Polychromatic418967fa.accept_10_8_3_1_1_1316 18 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 153 281 (Polychromatic418967fa.accept_13_4_10_8_1_1817 17 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 153 281 (accept_3_2 16 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 153 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 15 153
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 14 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 153 281 (accept_3_2 13 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 153 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 153 281 (Polychromatic418967fa.accept_13_11_10_8_1_1804 11 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 153 281 (accept_3_2 10 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 153 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 9 153 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 8 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 153 281 (accept_3_2 7 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  153 281 (Polychromatic418967fa.accept_15_6_3_11_1_848 6 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 153 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 5 153 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 153 281 (accept_3_2 4 153 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 153 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 3 153 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 153 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 2 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 153 281 (accept_3_2 1 153 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 153
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 130 152 281 (Eq.refl Bool.true) (allA_succ_of_accept 129 152 281
  (Polychromatic418967fa.accept_6_3_2_5_1_32 129 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 128 152 281 (Polychromatic418967fa.accept_13_11_9_8_1_1125 128 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 152 281 (accept_3_2 127 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 126 152 281 (Polychromatic418967fa.accept_10_6_2_1_1_494 126 152 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 152 281
  (Polychromatic418967fa.accept_7_6_5_1_1_416 125 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 152 281 (accept_3_2 124 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 123 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 152 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 122 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 152 281 (accept_3_2 121 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 152 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 120 152
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 152 281
  (Polychromatic418967fa.accept_10_9_2_1_1_840 119 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 152 281 (accept_3_2 118 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 117 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 152 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 116 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 152 281 (accept_3_2 115 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 152 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 114 152
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 152 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 113 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 152 281 (accept_3_2 112 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 111 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 152 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 110 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 152 281 (accept_3_2 109 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 152 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 108 152
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 152 281
  (Polychromatic418967fa.accept_13_3_9_8_1_4202 107 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 152 281 (accept_3_2 106 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 105 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 152 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 104 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 152 281 (accept_3_2 103 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 152 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 102 152
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 152 281
  (Polychromatic418967fa.accept_7_3_5_1_1_72 101 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 152 281 (accept_3_2 100 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 99 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 152 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 98 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 152 281 (accept_3_2 97 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 152 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 96 152 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 152 281
  (Polychromatic418967fa.accept_7_4_5_1_1_418 95 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 152 281 (accept_3_2 94 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 152 281 (Polychromatic418967fa.accept_13_1_9_8_1_1734 92 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 152 281 (accept_3_2 91 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 152 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 90 152 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 152 281
  (Polychromatic418967fa.accept_10_9_2_1_1_840 89 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 152 281 (accept_3_2 88 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 87 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 152 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 86 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 152 281 (accept_3_2 85 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 152 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 84 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 152 281
  (Polychromatic418967fa.accept_7_6_5_1_1_416 83 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 152 281 (accept_3_2 82 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 152 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 80 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 152 281 (accept_3_2 79 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 152 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 78 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 152 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 77 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 152 281 (accept_3_2 76 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 75 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 152 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 74 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 152 281 (accept_3_2 73 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 152 281 (Polychromatic418967fa.accept_13_7_9_8_1_188 72 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 152 281
  (Polychromatic418967fa.accept_16_7_8_9_1_9427 71 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 152 281 (accept_3_2 70 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 152 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 68 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 152 281 (accept_3_2 67 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 152 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 66 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 152 281
  (Polychromatic418967fa.accept_15_5_2_11_1_1596 65 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 152 281 (accept_3_2 64 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 63 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 152 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 62 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 152 281 (accept_3_2 61 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 152 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 60 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 152 281
  (Polychromatic418967fa.accept_7_3_5_1_1_72 59 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 152 281 (accept_3_2 58 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 152 281 (Polychromatic418967fa.accept_10_6_2_1_1_494 56 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 152 281 (accept_3_2 55 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 152 281 (Polychromatic418967fa.accept_15_9_2_11_1_2391 54 152
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 152 281
  (Polychromatic418967fa.accept_7_4_5_1_1_418 53 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 152 281 (accept_3_2 52 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 51 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 152 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 50 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 152 281 (accept_3_2 49 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 152 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 48 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 152 281
  (Polychromatic418967fa.accept_11_3_9_6_1_105 47 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 152 281 (accept_3_2 46 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 152 281 (Polychromatic418967fa.accept_16_12_8_9_1_2583 44 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 152 281 (accept_3_2 43 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 152 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 42 152 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 152 281
  (Polychromatic418967fa.accept_7_6_5_1_1_416 41 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 152 281 (accept_3_2 40 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 39 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 152 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 38 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 152 281 (accept_3_2 37 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 152 281 (Polychromatic418967fa.accept_10_6_2_1_1_494 36 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 152 281
  (Polychromatic418967fa.accept_15_5_2_11_1_1596 35 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 152 281 (accept_3_2 34 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 152 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 32 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 152 281 (accept_3_2 31 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 152 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 30 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 152 281
  (Polychromatic418967fa.accept_10_9_2_1_1_840 29 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 152 281 (accept_3_2 28 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 27 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 152 281 (Polychromatic418967fa.accept_10_6_2_1_1_494 26 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 152 281 (accept_3_2 25 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 152 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 24 152 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 152 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 23 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 152 281 (accept_3_2 22 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 152 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 20 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 152 281 (accept_3_2 19 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 152 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 18 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 152 281
  (Polychromatic418967fa.accept_7_3_5_1_1_72 17 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 152 281 (accept_3_2 16 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 15 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 152 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 14 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 152 281 (accept_3_2 13 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 152 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 12 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 152 281
  (Polychromatic418967fa.accept_7_4_5_1_1_418 11 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 152 281 (accept_3_2 10 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 152 281 (Polychromatic418967fa.accept_17_8_16_9_1_8952 8 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 152 281 (accept_3_2 7 152 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 152 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 6 152 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 152 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 5 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 152 281 (accept_3_2 4 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  152 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 3 152 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 152 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 2 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 152 281 (accept_3_2 1 152 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 152
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 131 151 281 (Eq.refl Bool.true) (allA_of_3_0 131 151 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 132 150 281 (Eq.refl Bool.true) (allA_succ_of_accept 131 150 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 131 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 130 150 281 (accept_3_2 130 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  129 150 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 129 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 128 150 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 128 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 150 281 (accept_3_2 127 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 126 150 281 (Polychromatic418967fa.accept_13_9_7_8_1_1122 126 150
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 150 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 125 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 150 281 (accept_3_2 124 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 150 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 123 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 150 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 122 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 150 281 (accept_3_2 121 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 150 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 120 150
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 150 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 119 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 150 281 (accept_3_2 118 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 150 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 117 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 150 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 116 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 150 281 (accept_3_2 115 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 150 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 114 150
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 150 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 113 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 150 281 (accept_3_2 112 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 150 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 111 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 150 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 110 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 150 281 (accept_3_2 109 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 150 281 (Polychromatic418967fa.accept_19_13_17_15_1_7928 108
  150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 150 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 107 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 150 281 (accept_3_2 106 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 150 281 (Polychromatic418967fa.accept_13_1_7_8_1_1796 105 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 150 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 104 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 150 281 (accept_3_2 103 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 150 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 102 150
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 150 281
  (Polychromatic418967fa.accept_13_10_7_8_1_1794 101 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 150 281 (accept_3_2 100 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 150 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 150 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 150 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 98 150 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 150 281 (accept_3_2 97 150 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 150 281 (Polychromatic418967fa.accept_7_5_3_1_1_424
  96 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 150 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 95 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 150 281 (accept_3_2 94 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 150 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 93 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 150 281 (Polychromatic418967fa.accept_13_1_7_8_1_1796 92 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 150 281 (accept_3_2 91 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 150 281 (Polychromatic418967fa.accept_13_12_7_8_1_1104 90 150
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 150 281
  (Polychromatic418967fa.accept_7_5_3_1_1_424 89 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 150 281 (accept_3_2 88 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 150 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 150 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 86 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 150 281 (accept_3_2 85 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 150 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 84 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 150 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 83 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 150 281 (accept_3_2 82 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 150 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 81 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 150 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 80 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 150 281 (accept_3_2 79 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 150 281 (Polychromatic418967fa.accept_11_1_7_6_1_378 78 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 150 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 77 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 150 281 (accept_3_2 76 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 150 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 150 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 74 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 150 281 (accept_3_2 73 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 150 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 72 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 150 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 71 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 150 281 (accept_3_2 70 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 150 281 (Polychromatic418967fa.accept_18_15_6_11_1_5651 69 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 150 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 68 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 150 281 (accept_3_2 67 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 150 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 66 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 150 281
  (Polychromatic418967fa.accept_7_2_3_1_1_10 65 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 150 281 (accept_3_2 64 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 150 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 150 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 62 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 150 281 (accept_3_2 61 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 150 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 60 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 150 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 150 281 (accept_3_2 58 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 150 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 57 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 150 281 (Polychromatic418967fa.accept_11_1_7_6_1_378 56 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 150 281 (accept_3_2 55 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 150 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 54 150 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 150 281
  (Polychromatic418967fa.accept_7_4_3_1_1_87 53 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 150 281 (accept_3_2 52 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 150 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 150 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 50 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 150 281 (accept_3_2 49 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 150 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 48 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 150 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 150 281 (accept_3_2 46 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 150 281 (Polychromatic418967fa.accept_11_1_7_6_1_378 45 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 150 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 44 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 150 281 (accept_3_2 43 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 150 281 (Polychromatic418967fa.accept_13_3_7_8_1_4192 42 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 150 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 41 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 150 281 (accept_3_2 40 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 150 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 150 281 (Polychromatic418967fa.accept_13_12_7_8_1_1104 38 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 150 281 (accept_3_2 37 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 150 281 (Polychromatic418967fa.accept_13_10_7_8_1_1794 36 150
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 150 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 150 281 (accept_3_2 34 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 150 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 33 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 150 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 32 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 150 281 (accept_3_2 31 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 150 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 30 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 150 281
  (Polychromatic418967fa.accept_13_3_7_8_1_4192 29 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 150 281 (accept_3_2 28 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 150 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 150 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 26 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 150 281 (accept_3_2 25 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 150 281 (Polychromatic418967fa.accept_19_5_17_15_1_9225 24 150 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 150 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 150 281 (accept_3_2 22 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 150 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 21 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 150 281 (Polychromatic418967fa.accept_19_1_17_15_1_7897 20 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 150 281 (accept_3_2 19 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 150 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 18 150 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 150 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 17 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 150 281 (accept_3_2 16 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 150 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 150 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 14 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 150 281 (accept_3_2 13 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 150 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 12 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 150 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 11 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 150 281 (accept_3_2 10 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  150 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 9 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 150 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 8 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 150 281 (accept_3_2 7 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 150 281 (Polychromatic418967fa.accept_21_6_3_8_1_9928 6 150 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 150 281
  (Polychromatic418967fa.accept_7_5_3_1_1_424 5 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 150 281 (accept_3_2 4 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  150 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 150 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 150 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 2 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 150 281 (accept_3_2 1 150 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 150
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 133 149 281 (Eq.refl Bool.true) (allA_succ_of_accept 132 149 281
  (Polychromatic418967fa.accept_7_6_2_1_1_214 132 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 131 149 281 (Polychromatic418967fa.accept_13_1_6_8_1_208 131 149 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 130 149 281 (accept_3_2 130 149 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 129 149 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 129 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 128 149 281
  (Polychromatic418967fa.accept_10_8_9_1_1_189 128 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 127 149 281 (accept_3_2 127 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  126 149 281 (Polychromatic418967fa.accept_16_14_5_9_1_5901 126 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 125 149 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 125 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 149 281 (accept_3_2 124 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 123 149 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 123 149
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 149 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 122 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 121 149 281 (accept_3_2 121 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  120 149 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 120 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 119 149 281 (Polychromatic418967fa.accept_13_2_6_8_1_1092 119 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 149 281 (accept_3_2 118 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 149 281 (Polychromatic418967fa.accept_15_12_14_11_1_4375 117
  149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 149 281
  (Polychromatic418967fa.accept_8_4_5_1_1_299 116 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 149 281 (accept_3_2 115 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 149 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 114 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 149 281 (Polychromatic418967fa.accept_16_1_5_9_1_1649 113 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 149 281 (accept_3_2 112 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 149 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 111 149
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 149 281
  (Polychromatic418967fa.accept_16_14_5_9_1_5901 110 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 149 281 (accept_3_2 109 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 108 149 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 108 149 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 149 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 107 149
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 149 281 (accept_3_2 106 149
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 149 281
  (Polychromatic418967fa.accept_9_6_5_2_1_421 105 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 149 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 104 149 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 149 281 (accept_3_2 103 149 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 149 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 102 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 149 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 101 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 149 281 (accept_3_2 100 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 149 281 (Polychromatic418967fa.accept_21_15_2_8_1_14291 99 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 149 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 98 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 149 281 (accept_3_2 97 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 149 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 96 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 149 281
  (Polychromatic418967fa.accept_10_5_9_1_1_187 95 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 149 281 (accept_3_2 94 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 149 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 93 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 149 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 92 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 149 281 (accept_3_2 91 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 149 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 90 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 149 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 89 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 149 281 (accept_3_2 88 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 149 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 87 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 149 281 (Polychromatic418967fa.accept_18_14_5_11_1_5676 86 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 149 281 (accept_3_2 85 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 149 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 84 149 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 149 281
  (Polychromatic418967fa.accept_7_6_2_1_1_214 83 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 149 281 (accept_3_2 82 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 149 281 (Polychromatic418967fa.accept_16_1_5_9_1_1649 81 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 149 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 80 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 149 281 (accept_3_2 79 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 149 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 78 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 149 281
  (Polychromatic418967fa.accept_16_13_5_9_1_4682 77 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 149 281 (accept_3_2 76 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 149 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 75 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 149 281 (Polychromatic418967fa.accept_24_2_5_17_1_12277 74 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 149 281 (accept_3_2 73 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 149 281 (Polychromatic418967fa.accept_10_2_9_1_1_185 72 149
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 149 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 71 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 149 281 (accept_3_2 70 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 149 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 69 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 149 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 68 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 149 281 (accept_3_2 67 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 149 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 66 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 149 281
  (Polychromatic418967fa.accept_10_5_9_1_1_187 65 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 149 281 (accept_3_2 64 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 149 281 (Polychromatic418967fa.accept_13_11_6_8_1_1121 63 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 149 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 62 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 149 281 (accept_3_2 61 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 149 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 60 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 149 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 59 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 149 281 (accept_3_2 58 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 149 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 57 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 149 281 (Polychromatic418967fa.accept_17_5_13_9_1_9018 56 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 149 281 (accept_3_2 55 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 149 281 (Polychromatic418967fa.accept_13_2_6_8_1_1092 54 149
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 149 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 53 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 149 281 (accept_3_2 52 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 149 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 51 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 149 281 (Polychromatic418967fa.accept_13_11_6_8_1_1121 50 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 149 281 (accept_3_2 49 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 149 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 48 149 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 149 281
  (Polychromatic418967fa.accept_21_5_2_8_1_5267 47 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 149 281 (accept_3_2 46 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 149 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 45 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 149 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 44 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 149 281 (accept_3_2 43 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 149 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 42 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 149 281
  (Polychromatic418967fa.accept_7_6_2_1_1_214 41 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 149 281 (accept_3_2 40 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 149 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 39 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 149 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 38 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 149 281 (accept_3_2 37 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 149 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 36 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 149 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 35 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 149 281 (accept_3_2 34 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 149 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 33 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 149 281 (Polychromatic418967fa.accept_10_2_9_1_1_185 32 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 149 281 (accept_3_2 31 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 149 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 30 149 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 149 281
  (Polychromatic418967fa.accept_16_13_5_9_1_4682 29 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 149 281 (accept_3_2 28 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 149 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 27 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 149 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 26 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 149 281 (accept_3_2 25 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 149 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 24 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 149 281
  (Polychromatic418967fa.accept_24_23_5_17_1_12309 23 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 149 281 (accept_3_2 22 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 149 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 21 149 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 149 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 20 149 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 149 281 (accept_3_2 19 149 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 149 281 (Polychromatic418967fa.accept_10_8_9_1_1_189
  18 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 149 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 17 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 149 281 (accept_3_2 16 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 149 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 15 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 149 281 (Polychromatic418967fa.accept_13_1_6_8_1_208 14 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 149 281 (accept_3_2 13 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 149 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 12 149 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 149 281
  (Polychromatic418967fa.accept_13_11_6_8_1_1121 11 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 149 281 (accept_3_2 10 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  149 281 (Polychromatic418967fa.accept_24_9_5_17_1_10613 9 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 149 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 8 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 149 281 (accept_3_2 7 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 149 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 6 149 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 149 281
  (Polychromatic418967fa.accept_10_5_9_1_1_187 5 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 149 281 (accept_3_2 4 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  149 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 3 149 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 149 281 (Polychromatic418967fa.accept_10_2_9_1_1_185 2 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 149 281 (accept_3_2 1 149 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 149
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 134 148 281 (Eq.refl Bool.true) (allA_of_3_0 134 148 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 135 147 281 (Eq.refl Bool.true) (allA_succ_of_accept 134 147 281 (Polychromatic418967fa.accept_4_2_3_1_1_2
  134 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 133 147 281 (accept_3_2
  133 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 132 147 281
  (Polychromatic418967fa.accept_9_6_3_2_1_431 132 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 131 147 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 131 147 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 130 147 281 (accept_3_2 130 147 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 129 147 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 129 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 128 147 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 128 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 127 147 281 (accept_3_2 127 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  126 147 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 126 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 125 147 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 125 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 147 281 (accept_3_2 124 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 123 147 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 123 147
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 147 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 122 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 121 147 281 (accept_3_2 121 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  120 147 281 (Polychromatic418967fa.accept_14_8_7_1_1_1615 120 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 119 147 281 (Polychromatic418967fa.accept_15_14_12_11_1_1572 119 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 147 281 (accept_3_2 118 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 147 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 117 147
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 147 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 116 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 147 281 (accept_3_2 115 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 147 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 114 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 147 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 113 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 147 281 (accept_3_2 112 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 147 281 (Polychromatic418967fa.accept_14_13_7_1_1_1618 111
  147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 147 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 110 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 147 281 (accept_3_2 109 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 147 281 (Polychromatic418967fa.accept_16_12_3_9_1_5886 108 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 107 147 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 107 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 147 281 (accept_3_2 106 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 147 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 105 147
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 147 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 104 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 147 281 (accept_3_2 103 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 147 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 147 281 (Polychromatic418967fa.accept_11_2_4_6_1_2412 101 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 147 281 (accept_3_2 100 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 147 281 (Polychromatic418967fa.accept_19_4_14_15_1_9231 99 147
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 147 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 98 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 147 281 (accept_3_2 97 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 147 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 96 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 147 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 95 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 147 281 (accept_3_2 94 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 147 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 93 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 147 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 92 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 147 281 (accept_3_2 91 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 147 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 147 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 89 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 147 281 (accept_3_2 88 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 147 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 87 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 147 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 86 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 147 281 (accept_3_2 85 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 147 281 (Polychromatic418967fa.accept_10_4_7_1_1_471 84 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 147 281 (Polychromatic418967fa.accept_14_13_7_1_1_1618 83 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 147 281 (accept_3_2 82 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 147 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 81 147
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 147 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 80 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 147 281 (accept_3_2 79 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 147 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 147 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 77 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 147 281 (accept_3_2 76 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 147 281 (Polychromatic418967fa.accept_13_10_4_8_1_2570 75 147 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 147 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 147 281 (accept_3_2 73 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 147 281 (Polychromatic418967fa.accept_22_6_15_17_1_4635 72 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 147 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 71 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 147 281 (accept_3_2 70 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 147 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 69 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 147 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 68 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 147 281 (accept_3_2 67 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 147 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 147 281 (Polychromatic418967fa.accept_23_19_9_5_1_14090 65 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 147 281 (accept_3_2 64 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 147 281 (Polychromatic418967fa.accept_13_11_4_8_1_1098 63 147
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 147 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 147 281 (accept_3_2 61 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 147 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 60 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 147 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 59 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 147 281 (accept_3_2 58 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 147 281 (Polychromatic418967fa.accept_11_2_4_6_1_2412 57 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 147 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 56 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 147 281 (accept_3_2 55 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 147 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 147 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 53 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 147 281 (accept_3_2 52 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 147 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 51 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 147 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 147 281 (accept_3_2 49 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 147 281 (Polychromatic418967fa.accept_13_9_4_8_1_1752 48 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 147 281 (Polychromatic418967fa.accept_23_1_9_5_1_17261 47 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 147 281 (accept_3_2 46 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 147 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 45 147
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 147 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 44 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 147 281 (accept_3_2 43 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 147 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 147 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 41 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 147 281 (accept_3_2 40 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 147 281 (Polychromatic418967fa.accept_16_7_3_9_1_2557 39 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 147 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 147 281 (accept_3_2 37 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 147 281 (Polychromatic418967fa.accept_10_6_7_1_1_1297 36 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 147 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 35 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 147 281 (accept_3_2 34 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 147 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 33 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 147 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 32 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 147 281 (accept_3_2 31 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 147 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 147 281 (Polychromatic418967fa.accept_15_14_12_11_1_1572 29 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 147 281 (accept_3_2 28 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 147 281 (Polychromatic418967fa.accept_14_13_7_1_1_1618 27 147
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 147 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 147 281 (accept_3_2 25 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 147 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 24 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 147 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 23 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 147 281 (accept_3_2 22 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 147 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 21 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 147 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 20 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 147 281 (accept_3_2 19 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 147 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 147 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 17 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 147 281 (accept_3_2 16 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 147 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 15 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 147 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 147 281 (accept_3_2 13 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 147 281 (Polychromatic418967fa.accept_13_12_4_8_1_1120 12 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 147 281 (Polychromatic418967fa.accept_13_11_4_8_1_1098 11 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 147 281 (accept_3_2 10 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 147 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 9 147 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 147 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 8 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 147 281 (accept_3_2 7 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  147 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 147 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 5 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 147 281 (accept_3_2 4 147 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 147 281 (Polychromatic418967fa.accept_17_3_11_9_1_5100 3 147 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 147 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 147 281 (accept_3_2 1 147 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 147
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 136 146 281 (Eq.refl Bool.true) (allA_succ_of_accept 135 146 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 135 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 134 146 281 (Polychromatic418967fa.accept_16_6_2_9_1_5897 134 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 133 146 281 (accept_3_2 133 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 132 146 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 132 146 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 131 146 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 131 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 130 146 281 (accept_3_2 130 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  129 146 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 129 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 128 146 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 128 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 146 281 (accept_3_2 127 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 126 146 281 (Polychromatic418967fa.accept_13_9_3_8_1_573 126 146
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 146 281
  (Polychromatic418967fa.accept_10_5_6_1_1_836 125 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 146 281 (accept_3_2 124 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 123 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 146 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 122 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 146 281 (accept_3_2 121 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 146 281 (Polychromatic418967fa.accept_17_1_10_9_1_3884 120
  146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 146 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 119 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 146 281 (accept_3_2 118 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 146 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 117 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 146 281 (Polychromatic418967fa.accept_12_8_2_5_1_844 116 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 146 281 (accept_3_2 115 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 146 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 114 146
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 146 281
  (Polychromatic418967fa.accept_13_9_3_8_1_573 113 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 146 281 (accept_3_2 112 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 111 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 146 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 110 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 146 281 (accept_3_2 109 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 146 281 (Polychromatic418967fa.accept_11_9_3_6_1_797 108 146
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 146 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 107 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 146 281 (accept_3_2 106 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 146 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 105 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 146 281 (Polychromatic418967fa.accept_12_8_2_5_1_844 104 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 146 281 (accept_3_2 103 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 146 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 102 146
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 146 281
  (Polychromatic418967fa.accept_17_16_10_9_1_11361 101 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 146 281 (accept_3_2 100 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 146 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 146 281 (Polychromatic418967fa.accept_13_7_3_8_1_1750 98 146
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 146 281 (accept_3_2 97 146
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 146 281
  (Polychromatic418967fa.accept_7_5_6_1_1_407 96 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 95 146 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 146 281 (accept_3_2 94 146 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 146 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 146 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296
  92 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 146 281 (accept_3_2 91
  146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 146 281
  (Polychromatic418967fa.accept_19_14_13_15_1_2532 90 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 146 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 89 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 146 281 (accept_3_2 88 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 146 281
  (Polychromatic418967fa.accept_7_2_6_1_1_73 86 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 146 281 (accept_3_2 85 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 146 281 (Polychromatic418967fa.accept_17_16_10_9_1_11361 84 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 83 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 83 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 146 281 (accept_3_2 82 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 146 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 146 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 146 281
  (Polychromatic418967fa.accept_12_8_2_5_1_844 80 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 146 281 (accept_3_2 79 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 146 281 (Polychromatic418967fa.accept_19_2_13_15_1_9274 78 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 146 281 (Polychromatic418967fa.accept_10_7_6_1_1_486 77 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 146 281 (accept_3_2 76 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 146 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 146 281
  (Polychromatic418967fa.accept_11_8_3_6_1_1855 74 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 146 281 (accept_3_2 73 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 146 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 72 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 146 281 (accept_3_2 70 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 146 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 146 281
  (Polychromatic418967fa.accept_7_5_6_1_1_407 68 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 146 281 (accept_3_2 67 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 146 281 (Polychromatic418967fa.accept_19_9_13_15_1_3677 66 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 146 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 65 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 146 281 (accept_3_2 64 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 146 281
  (Polychromatic418967fa.accept_10_2_6_1_1_1296 62 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 146 281 (accept_3_2 61 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 146 281 (Polychromatic418967fa.accept_16_12_2_9_1_3461 60 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 146 281 (accept_3_2 58 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 146 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 146 281
  (Polychromatic418967fa.accept_12_8_2_5_1_844 56 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 146 281 (accept_3_2 55 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 146 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 54 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 146 281 (Polychromatic418967fa.accept_11_9_3_6_1_797 53 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 146 281 (accept_3_2 52 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 146 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 146 281
  (Polychromatic418967fa.accept_13_11_3_8_1_1786 50 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 146 281 (accept_3_2 49 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 146 281 (Polychromatic418967fa.accept_13_9_3_8_1_573 48 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 146 281 (accept_3_2 46 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 146 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 146 281
  (Polychromatic418967fa.accept_7_2_6_1_1_73 44 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 146 281 (accept_3_2 43 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 146 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 42 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 146 281 (Polychromatic418967fa.accept_11_8_3_6_1_1855 41 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 146 281 (accept_3_2 40 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 146 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 146 281
  (Polychromatic418967fa.accept_16_6_2_9_1_5897 38 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 146 281 (accept_3_2 37 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 146 281 (Polychromatic418967fa.accept_19_17_13_15_1_1402 36 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 35 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 146 281 (accept_3_2 34 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 146 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 146 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 146 281
  (Polychromatic418967fa.accept_10_2_6_1_1_1296 32 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 146 281 (accept_3_2 31 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 146 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 30 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 146 281 (Polychromatic418967fa.accept_22_7_14_17_1_17260 29 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 146 281 (accept_3_2 28 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 146 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 146 281
  (Polychromatic418967fa.accept_7_5_6_1_1_407 26 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 146 281 (accept_3_2 25 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 146 281 (Polychromatic418967fa.accept_13_11_3_8_1_1786 24 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 23 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 146 281 (accept_3_2 22 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 146 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 146 281
  (Polychromatic418967fa.accept_11_9_3_6_1_797 20 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 146 281 (accept_3_2 19 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 146 281 (Polychromatic418967fa.accept_13_5_3_8_1_1117 18 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 146 281 (Polychromatic418967fa.accept_10_7_6_1_1_486 17 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 146 281 (accept_3_2 16 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 146 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 146 281
  (Polychromatic418967fa.accept_18_14_2_11_1_4384 14 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 146 281 (accept_3_2 13 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 12 146 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 146 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 146 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 146 281 (accept_3_2 10 146 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 146 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 9
  146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 146 281
  (Polychromatic418967fa.accept_11_8_3_6_1_1855 8 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 146 281 (accept_3_2 7 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  146 281 (Polychromatic418967fa.accept_16_6_2_9_1_5897 6 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 146 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 5 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 146 281 (accept_3_2 4 146 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 146 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 146 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 146 281
  (Polychromatic418967fa.accept_7_2_6_1_1_73 2 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 146 281 (accept_3_2 1 146 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 146
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 137 145 281 (Eq.refl Bool.true) (allA_of_3_0 137 145 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 138 144 281 (Eq.refl Bool.true) (allA_succ_of_accept 137 144 281
  (Polychromatic418967fa.accept_10_7_4_1_1_1319 137 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 136 144 281 (accept_3_2 136 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  135 144 281 (Polychromatic418967fa.accept_10_5_4_1_1_842 135 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 134 144 281 (Polychromatic418967fa.accept_19_1_11_15_1_2459 134 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 133 144 281 (accept_3_2 133 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 132 144 281 (Polychromatic418967fa.accept_31_8_20_2_1_17259 132
  144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 131 144 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 131 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 130 144 281 (accept_3_2 130 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  129 144 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 129 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 128 144 281 (Polychromatic418967fa.accept_11_7_1_6_1_1281 128 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 144 281 (accept_3_2 127 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 126 144 281 (Polychromatic418967fa.accept_11_5_1_6_1_774 126 144
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 144 281
  (Polychromatic418967fa.accept_10_5_4_1_1_842 125 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 144 281 (accept_3_2 124 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 144 281 (Polychromatic418967fa.accept_13_6_1_8_1_1116 123 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 144 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 122 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 144 281 (accept_3_2 121 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 144 281 (Polychromatic418967fa.accept_17_1_8_9_1_1810 120 144
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 144 281
  (Polychromatic418967fa.accept_19_5_11_15_1_2460 119 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 118 144 281 (accept_3_2 118 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 117 144 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 117 144 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 144 281 (Polychromatic418967fa.accept_13_12_1_8_1_1779 116
  144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 144 281 (accept_3_2 115
  144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 144 281
  (Polychromatic418967fa.accept_21_9_18_8_1_11475 114 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 144 281 (Polychromatic418967fa.accept_13_9_1_8_1_1742 113 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 144 281 (accept_3_2 112 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 144 281 (Polychromatic418967fa.accept_13_7_1_8_1_1778 111 144
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 144 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 110 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 144 281 (accept_3_2 109 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 144 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 108 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 144 281 (Polychromatic418967fa.accept_10_7_4_1_1_1319 107 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 144 281 (accept_3_2 106 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 144 281 (Polychromatic418967fa.accept_10_5_4_1_1_842 105 144
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 144 281
  (Polychromatic418967fa.accept_11_5_1_6_1_774 104 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 144 281 (accept_3_2 103 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 144 281 (Polychromatic418967fa.accept_13_11_1_8_1_1776 102 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 101 144 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 101 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 144 281 (accept_3_2 100 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 144 281 (Polychromatic418967fa.accept_19_4_11_15_1_3743 99 144
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 144 281
  (Polychromatic418967fa.accept_13_7_1_8_1_1778 98 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 144 281 (accept_3_2 97 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 144 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 96 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 144 281 (Polychromatic418967fa.accept_10_5_4_1_1_842 95 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 144 281 (accept_3_2 94 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 144 281 (Polychromatic418967fa.accept_11_5_1_6_1_774 93 144
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 144 281
  (Polychromatic418967fa.accept_15_2_9_11_1_1551 92 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 144 281 (accept_3_2 91 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 144 281 (Polychromatic418967fa.accept_13_12_1_8_1_1779 90 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 144 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 89 144 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 144 281 (accept_3_2 88 144 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 144 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 87 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 144 281
  (Polychromatic418967fa.accept_17_1_8_9_1_1810 86 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 144 281 (accept_3_2 85 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 144 281 (Polychromatic418967fa.accept_11_7_1_6_1_1281 84 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 144 281 (Polychromatic418967fa.accept_13_5_1_8_1_1115 83 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 144 281 (accept_3_2 82 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 144 281 (Polychromatic418967fa.accept_14_11_4_1_1_4255 81 144
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 144 281
  (Polychromatic418967fa.accept_7_3_4_1_1_71 80 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 144 281 (accept_3_2 79 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 144 281 (Polychromatic418967fa.accept_19_2_11_15_1_2404 78 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 144 281 (Polychromatic418967fa.accept_10_7_4_1_1_1319 77 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 144 281 (accept_3_2 76 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 144 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 75 144 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 144 281
  (Polychromatic418967fa.accept_13_9_1_8_1_1742 74 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 144 281 (accept_3_2 73 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 144 281 (Polychromatic418967fa.accept_13_7_1_8_1_1778 72 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 144 281 (Polychromatic418967fa.accept_11_5_1_6_1_774 71 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 144 281 (accept_3_2 70 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 144 281 (Polychromatic418967fa.accept_17_1_8_9_1_1810 69 144
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 144 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 68 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 144 281 (accept_3_2 67 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 144 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 66 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 144 281 (Polychromatic418967fa.accept_10_5_4_1_1_842 65 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 144 281 (accept_3_2 64 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 144 281 (Polychromatic418967fa.accept_13_11_1_8_1_1776 63 144
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 144 281
  (Polychromatic418967fa.accept_11_7_1_6_1_1281 62 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 144 281 (accept_3_2 61 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 144 281 (Polychromatic418967fa.accept_11_5_1_6_1_774 60 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 144 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 59 144 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 144 281 (accept_3_2 58 144 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 144 281 (Polychromatic418967fa.accept_10_7_4_1_1_1319 57 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 144 281
  (Polychromatic418967fa.accept_27_2_9_11_1_11691 56 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 144 281 (accept_3_2 55 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 144 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 54 144 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 144 281 (Polychromatic418967fa.accept_14_11_4_1_1_4255 53 144
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 144 281 (accept_3_2 52 144
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 144 281
  (Polychromatic418967fa.accept_11_7_1_6_1_1281 51 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 144 281 (Polychromatic418967fa.accept_13_11_1_8_1_1776 50 144 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 144 281 (accept_3_2 49 144 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 144 281 (Polychromatic418967fa.accept_13_9_1_8_1_1742 48 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 144 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 47 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 144 281 (accept_3_2 46 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 144 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 45 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 144 281 (Polychromatic418967fa.accept_13_5_1_8_1_1115 44 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 144 281 (accept_3_2 43 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 144 281 (Polychromatic418967fa.accept_19_4_11_15_1_3743 42 144
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 144 281
  (Polychromatic418967fa.accept_23_18_6_5_1_17258 41 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 144 281 (accept_3_2 40 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 144 281 (Polychromatic418967fa.accept_14_11_4_1_1_4255 39 144 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 144 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 38 144 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 144 281 (accept_3_2 37 144 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 144 281 (Polychromatic418967fa.accept_15_6_9_11_1_858
  36 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 144 281
  (Polychromatic418967fa.accept_10_5_4_1_1_842 35 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 144 281 (accept_3_2 34 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 144 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 33 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 144 281 (Polychromatic418967fa.accept_13_6_1_8_1_1116 32 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 144 281 (accept_3_2 31 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 144 281 (Polychromatic418967fa.accept_20_10_4_1_1_8840 30 144
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 144 281
  (Polychromatic418967fa.accept_11_7_1_6_1_1281 29 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 144 281 (accept_3_2 28 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 144 281 (Polychromatic418967fa.accept_10_7_4_1_1_1319 27 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 144 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 26 144 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 144 281 (accept_3_2 25 144 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 144 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 24 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 144 281
  (Polychromatic418967fa.accept_17_6_8_9_1_1771 23 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 144 281 (accept_3_2 22 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 144 281 (Polychromatic418967fa.accept_15_6_9_11_1_858 21 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 144 281 (Polychromatic418967fa.accept_13_7_1_8_1_1778 20 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 144 281 (accept_3_2 19 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 144 281 (Polychromatic418967fa.accept_11_7_1_6_1_1281 18 144
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 144 281
  (Polychromatic418967fa.accept_7_3_4_1_1_71 17 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 144 281 (accept_3_2 16 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 144 281 (Polychromatic418967fa.accept_10_5_4_1_1_842 15 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 144 281 (Polychromatic418967fa.accept_19_14_11_15_1_9230 14 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 144 281 (accept_3_2 13 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 144 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 12 144 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 144 281
  (Polychromatic418967fa.accept_13_11_1_8_1_1776 11 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 144 281 (accept_3_2 10 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  144 281 (Polychromatic418967fa.accept_13_9_1_8_1_1742 9 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 144 281 (Polychromatic418967fa.accept_26_8_14_21_1_11859 8 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 144 281 (accept_3_2 7 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 144 281 (Polychromatic418967fa.accept_13_6_1_8_1_1116 6 144 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 144 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 5 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 144 281 (accept_3_2 4 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  144 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 3 144 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 144 281 (Polychromatic418967fa.accept_15_2_9_11_1_1551 2 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 144 281 (accept_3_2 1 144 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 144
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 139 143 281 (Eq.refl Bool.true) (allA_succ_of_accept 138 143 281 (Polychromatic418967fa.accept_4_2_3_1_1_2
  138 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 137 143 281
  (Polychromatic418967fa.accept_7_4_3_1_1_87 137 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 136 143 281 (accept_3_2 136 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  135 143 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 135 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 134 143 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 134 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 133 143 281 (accept_3_2 133 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 132 143 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 132 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 131 143 281
  (Polychromatic418967fa.accept_7_5_3_1_1_424 131 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 130 143 281 (accept_3_2 130 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  129 143 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 129 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 128 143 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 128 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 143 281 (accept_3_2 127 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 126 143 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 126 143 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 143 281
  (Polychromatic418967fa.accept_15_5_8_11_1_2350 125 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 124 143 281 (accept_3_2 124 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 123 143 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 123 143 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 143 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 122 143 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 143 281 (accept_3_2 121 143 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 143 281 (Polychromatic418967fa.accept_9_3_8_2_1_162
  120 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 143 281
  (Polychromatic418967fa.accept_19_5_10_15_1_5076 119 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 118 143 281 (accept_3_2 118 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 117 143 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 117 143 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 143 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 116 143
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 143 281 (accept_3_2 115 143
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 143 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 114 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 143 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 113 143 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 143 281 (accept_3_2 112 143 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 143 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 111 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 143 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 110 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 143 281 (accept_3_2 109 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 143 281 (Polychromatic418967fa.accept_10_8_3_1_1_1316 108 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 143 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 107 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 143 281 (accept_3_2 106 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 143 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 105 143
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 143 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 104 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 143 281 (accept_3_2 103 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 143 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 143 281 (Polychromatic418967fa.accept_19_6_10_15_1_10659 101 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 143 281 (accept_3_2 100 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 143 281 (Polychromatic418967fa.accept_19_4_10_15_1_9243 99 143
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 143 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 98 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 143 281 (accept_3_2 97 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 143 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 96 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 143 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 95 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 143 281 (accept_3_2 94 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 143 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 93 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 143 281
  (Polychromatic418967fa.accept_10_2_3_1_1_481 92 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 143 281 (accept_3_2 91 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 143 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 143 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 89 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 143 281 (accept_3_2 88 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 143 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 87 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 143 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 86 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 143 281 (accept_3_2 85 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 143 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 84 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 143 281 (Polychromatic418967fa.accept_17_15_7_9_1_1809 83 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 143 281 (accept_3_2 82 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 143 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 81 143 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 143 281
  (Polychromatic418967fa.accept_15_5_8_11_1_2350 80 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 143 281 (accept_3_2 79 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 143 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 143 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 77 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 143 281 (accept_3_2 76 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 143 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 75 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 143 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 143 281 (accept_3_2 73 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 143 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 72 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 143 281 (Polychromatic418967fa.accept_19_14_10_15_1_13366 71 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 143 281 (accept_3_2 70 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 143 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 69 143 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 143 281
  (Polychromatic418967fa.accept_7_5_3_1_1_424 68 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 143 281 (accept_3_2 67 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 143 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 143 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 65 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 143 281 (accept_3_2 64 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 143 281 (Polychromatic418967fa.accept_15_3_8_11_1_4386 63 143 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 143 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 62 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 143 281 (accept_3_2 61 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 143 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 60 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 143 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 59 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 143 281 (accept_3_2 58 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 143 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 57 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 143 281
  (Polychromatic418967fa.accept_16_8_15_9_1_4676 56 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 143 281 (accept_3_2 55 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 143 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 143 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 53 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 143 281 (accept_3_2 52 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 143 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 51 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 143 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 50 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 143 281 (accept_3_2 49 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 143 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 48 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 143 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 47 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 143 281 (accept_3_2 46 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 143 281 (Polychromatic418967fa.accept_20_5_3_1_1_10415 45 143 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 143 281
  (Polychromatic418967fa.accept_7_2_3_1_1_10 44 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 143 281 (accept_3_2 43 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 143 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 143 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 41 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 143 281 (accept_3_2 40 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 143 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 39 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 143 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 38 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 143 281 (accept_3_2 37 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 143 281 (Polychromatic418967fa.accept_17_2_7_9_1_2796 36 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 143 281 (Polychromatic418967fa.accept_15_5_8_11_1_2350 35 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 143 281 (accept_3_2 34 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 143 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 33 143 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 143 281
  (Polychromatic418967fa.accept_7_4_3_1_1_87 32 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 143 281 (accept_3_2 31 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 143 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 143 281 (Polychromatic418967fa.accept_22_7_11_17_1_9600 29 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 143 281 (accept_3_2 28 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 143 281 (Polychromatic418967fa.accept_15_12_8_11_1_4383 27 143
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 143 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 26 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 143 281 (accept_3_2 25 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 143 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 24 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 143 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 23 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 143 281 (accept_3_2 22 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 143 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 21 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 143 281
  (Polychromatic418967fa.accept_15_5_8_11_1_2350 20 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 143 281 (accept_3_2 19 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 143 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 143 281 (Polychromatic418967fa.accept_19_17_10_15_1_7927 17 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 143 281 (accept_3_2 16 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 143 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 15 143 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 143 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 14 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 143 281 (accept_3_2 13 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 143 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 12 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 143 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 11 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 143 281 (accept_3_2 10 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 143 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 9 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 143 281
  (Polychromatic418967fa.accept_10_8_3_1_1_1316 8 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 143 281 (accept_3_2 7 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  143 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 143 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 5 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 143 281 (accept_3_2 4 143 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 143 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 3 143 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 143 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 2 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 143 281 (accept_3_2 1 143 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 143
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 140 142 281 (Eq.refl Bool.true) (allA_of_3_0 140 142 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ 141 281 (allA_succ_of_accept 140 141 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 140 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 139 141 281 (accept_3_2 139 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 138 141 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 138 141
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 137 141 281
  (Polychromatic418967fa.accept_15_2_6_11_1_1587 137 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 136 141 281 (accept_3_2 136 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 135 141 281 (Polychromatic418967fa.accept_11_3_9_6_1_105 135 141 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 134 141 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 134 141
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 133 141 281 (accept_3_2 133 141
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 132 141 281
  (Polychromatic418967fa.accept_8_4_5_1_1_299 132 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 131 141 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 131 141 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 130 141 281 (accept_3_2 130 141 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 129 141 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 129 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 128 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 128 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 127 141 281 (accept_3_2 127 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  126 141 281 (Polychromatic418967fa.accept_13_9_11_8_1_195 126 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 125 141 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 125 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 141 281 (accept_3_2 124 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 123 141 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 123 141
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 122 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 121 141 281 (accept_3_2 121 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  120 141 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 120 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 119 141 281 (Polychromatic418967fa.accept_16_7_13_9_1_1653 119 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 141 281 (accept_3_2 118 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 141 281 (Polychromatic418967fa.accept_16_5_13_9_1_2594 117
  141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 116 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 141 281 (accept_3_2 115 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 141 281 (Polychromatic418967fa.accept_13_10_11_8_1_1770 114 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 113 141 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 113 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 141 281 (accept_3_2 112 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 141 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 111 141
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 110 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 141 281 (accept_3_2 109 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 141 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 108 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 141 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 107 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 141 281 (accept_3_2 106 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 141 281 (Polychromatic418967fa.accept_13_1_11_8_1_2562 105
  141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 104 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 141 281 (accept_3_2 103 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 141 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 102 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 141 281 (Polychromatic418967fa.accept_13_10_11_8_1_1770 101 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 141 281 (accept_3_2 100 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 141 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 99 141
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 98 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 141 281 (accept_3_2 97 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 141 281 (Polychromatic418967fa.accept_18_6_15_11_1_3141 96 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 141 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 95 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 141 281 (accept_3_2 94 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 141 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 93 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 92 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 141 281 (accept_3_2 91 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 141 281 (Polychromatic418967fa.accept_21_6_15_8_1_9895 90 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 141 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 89 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 141 281 (accept_3_2 88 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 141 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 87 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 86 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 141 281 (accept_3_2 85 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 141 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 84 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 141 281 (Polychromatic418967fa.accept_19_7_8_15_1_2448 83 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 141 281 (accept_3_2 82 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 141 281 (Polychromatic418967fa.accept_13_3_11_8_1_1094 81 141
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 80 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 141 281 (accept_3_2 79 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 141 281 (Polychromatic418967fa.accept_15_3_6_11_1_855 78 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 141 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 77 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 141 281 (accept_3_2 76 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 141 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 75 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 74 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 141 281 (accept_3_2 73 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 141 281 (Polychromatic418967fa.accept_25_22_16_6_1_17257 72 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 71 141 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 71 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 141 281 (accept_3_2 70 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 141 281 (Polychromatic418967fa.accept_11_3_9_6_1_105 69 141
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 68 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 141 281 (accept_3_2 67 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 141 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 66 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 141 281 (Polychromatic418967fa.accept_15_5_6_11_1_854 65 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 141 281 (accept_3_2 64 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 141 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 63 141
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 62 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 141 281 (accept_3_2 61 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 141 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 60 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 141 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 59 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 141 281 (accept_3_2 58 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 141 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 57 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 56 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 141 281 (accept_3_2 55 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 141 281 (Polychromatic418967fa.accept_15_9_6_11_1_1586 54 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 141 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 53 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 141 281 (accept_3_2 52 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 141 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 51 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 50 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 141 281 (accept_3_2 49 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 141 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 48 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 141 281 (Polychromatic418967fa.accept_11_3_9_6_1_105 47 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 141 281 (accept_3_2 46 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 141 281 (Polychromatic418967fa.accept_13_6_11_8_1_1111 45 141
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 44 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 141 281 (accept_3_2 43 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 141 281 (Polychromatic418967fa.accept_13_3_11_8_1_1094 42 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 141 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 41 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 141 281 (accept_3_2 40 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 141 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 39 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 38 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 141 281 (accept_3_2 37 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 141 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 36 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 141 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 35 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 141 281 (accept_3_2 34 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 141 281 (Polychromatic418967fa.accept_15_3_6_11_1_855 33 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 32 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 141 281 (accept_3_2 31 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 141 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 30 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 141 281 (Polychromatic418967fa.accept_13_3_11_8_1_1094 29 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 141 281 (accept_3_2 28 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 141 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 27 141
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 26 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 141 281 (accept_3_2 25 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 141 281 (Polychromatic418967fa.accept_15_9_6_11_1_1586 24 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 141 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 23 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 141 281 (accept_3_2 22 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 141 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 21 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 20 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 141 281 (accept_3_2 19 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 141 281 (Polychromatic418967fa.accept_15_3_6_11_1_855 18 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 141 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 17 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 141 281 (accept_3_2 16 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 141 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 15 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 14 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 141 281 (accept_3_2 13 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 141 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 12 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 141 281 (Polychromatic418967fa.accept_22_11_9_17_1_9599 11 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 141 281 (accept_3_2 10 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 141 281 (Polychromatic418967fa.accept_13_9_11_8_1_195 9 141 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 8 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 141 281 (accept_3_2 7 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  141 281 (Polychromatic418967fa.accept_13_6_11_8_1_1111 6 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 141 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 5 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 141 281 (accept_3_2 4 141 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 141 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 3 141 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 141 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 2 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 141 281 (accept_3_2 1 141 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 141
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 140 281 (allA_succ_of_accept 139 140 281 (accept_3_2 139 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 138 140 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 138 140 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 137 140 281 (Polychromatic418967fa.accept_13_7_10_8_1_567 137 140
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 136 140 281 (accept_3_2 136 140
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 135 140 281
  (Polychromatic418967fa.accept_6_3_2_5_1_32 135 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 134 140 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 134 140 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 133 140 281 (accept_3_2 133 140 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 132 140 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 132 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 131 140 281
  (Polychromatic418967fa.accept_16_3_12_9_1_8250 131 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 130 140 281 (accept_3_2 130 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 129 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 129 140 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 128 140 281 (Polychromatic418967fa.accept_13_11_10_8_1_1804 128
  140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 140 281 (accept_3_2 127
  140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 126 140 281
  (Polychromatic418967fa.accept_15_6_5_11_1_2378 126 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 125 140 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 125 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 140 281 (accept_3_2 124 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 123 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 123 140
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 140 281
  (Polychromatic418967fa.accept_12_2_8_5_1_408 122 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 121 140 281 (accept_3_2 121 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  120 140 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 120 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 119 140 281 (Polychromatic418967fa.accept_13_2_10_8_1_1126 119 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 140 281 (accept_3_2 118 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 117 140
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 140 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 116 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 140 281 (accept_3_2 115 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 140 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 114 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 140 281 (Polychromatic418967fa.accept_11_3_8_6_1_788 113 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 140 281 (accept_3_2 112 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 111 140
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 140 281
  (Polychromatic418967fa.accept_12_2_8_5_1_408 110 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 140 281 (accept_3_2 109 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 140 281 (Polychromatic418967fa.accept_13_4_10_8_1_1817 108 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 107 140 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 107 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 140 281 (accept_3_2 106 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 105 140
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 140 281
  (Polychromatic418967fa.accept_16_8_12_9_1_2569 104 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 103 140 281 (accept_3_2 103 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 102 140 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 102 140 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 140 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 101 140
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 140 281 (accept_3_2 100 140
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 140 281
  (Polychromatic418967fa.accept_6_3_2_5_1_32 99 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 140 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 98 140 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 140 281 (accept_3_2 97 140 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 140 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 96 140 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 140 281
  (Polychromatic418967fa.accept_13_4_10_8_1_1817 95 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 140 281 (accept_3_2 94 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 140 281 (Polychromatic418967fa.accept_15_2_5_11_1_1563 92 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 140 281 (accept_3_2 91 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 140 281 (Polychromatic418967fa.accept_13_12_10_8_1_3343 90 140
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 140 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 89 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 140 281 (accept_3_2 88 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 87 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 140 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 86 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 140 281 (accept_3_2 85 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 140 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 84 140 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 140 281
  (Polychromatic418967fa.accept_13_5_10_8_1_1127 83 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 140 281 (accept_3_2 82 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 140 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 80 140 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 140 281 (accept_3_2 79 140 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 140 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 78 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 140 281
  (Polychromatic418967fa.accept_8_5_4_1_1_111 77 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 140 281 (accept_3_2 76 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 75 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 140 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 74 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 140 281 (accept_3_2 73 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 140 281 (Polychromatic418967fa.accept_13_7_10_8_1_567 72 140
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 140 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 71 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 140 281 (accept_3_2 70 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 140 281 (Polychromatic418967fa.accept_15_8_5_11_1_2358 68 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 140 281 (accept_3_2 67 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 140 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 66 140 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 140 281
  (Polychromatic418967fa.accept_17_14_4_9_1_2792 65 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 140 281 (accept_3_2 64 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 63 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 140 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 62 140 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 140 281 (accept_3_2 61 140 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 140 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 60 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 140 281
  (Polychromatic418967fa.accept_13_7_10_8_1_567 59 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 140 281 (accept_3_2 58 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 140 281 (Polychromatic418967fa.accept_13_4_10_8_1_1817 56 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 140 281 (accept_3_2 55 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 140 281 (Polychromatic418967fa.accept_13_2_10_8_1_1126 54 140
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 140 281
  (Polychromatic418967fa.accept_8_5_4_1_1_111 53 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 140 281 (accept_3_2 52 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 51 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 140 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 50 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 140 281 (accept_3_2 49 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 140 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 48 140 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 140 281
  (Polychromatic418967fa.accept_11_3_8_6_1_788 47 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 140 281 (accept_3_2 46 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 140 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 44 140 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 140 281 (accept_3_2 43 140 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 140 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 42 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 140 281
  (Polychromatic418967fa.accept_13_2_10_8_1_1126 41 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 140 281 (accept_3_2 40 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 39 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 140 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 38 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 140 281 (accept_3_2 37 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 140 281 (Polychromatic418967fa.accept_11_3_8_6_1_788 36 140
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 140 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 35 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 140 281 (accept_3_2 34 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 140 281 (Polychromatic418967fa.accept_15_2_5_11_1_1563 32 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 140 281 (accept_3_2 31 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 140 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 30 140 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 140 281
  (Polychromatic418967fa.accept_8_5_4_1_1_111 29 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 140 281 (accept_3_2 28 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 27 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 140 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 26 140 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 140 281 (accept_3_2 25 140 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 140 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 24 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 140 281
  (Polychromatic418967fa.accept_15_8_5_11_1_2358 23 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 140 281 (accept_3_2 22 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 140 281 (Polychromatic418967fa.accept_13_7_10_8_1_567 20 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 140 281 (accept_3_2 19 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 140 281 (Polychromatic418967fa.accept_13_5_10_8_1_1127 18 140
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 140 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 17 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 140 281 (accept_3_2 16 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 15 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 140 281 (Polychromatic418967fa.accept_11_3_8_6_1_788 14 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 140 281 (accept_3_2 13 140 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 140 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 12 140 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 140 281
  (Polychromatic418967fa.accept_13_11_10_8_1_1804 11 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 140 281 (accept_3_2 10 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 140 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 140 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 8 140 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 140 281 (accept_3_2 7 140 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 140 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 6
  140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 140 281
  (Polychromatic418967fa.accept_8_5_4_1_1_111 5 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 140 281 (accept_3_2 4 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  140 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 3 140 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 140 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 2 140 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 140 281 (accept_3_2 1 140 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 140
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 139 281 (allA_of_3_0 139 139 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 138 281
  (allA_succ_of_accept 137 138 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 137 138 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 136 138 281 (accept_3_2 136 138 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 135 138 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 135 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 134 138 281
  (Polychromatic418967fa.accept_9_8_3_2_1_417 134 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 133 138 281 (accept_3_2 133 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  132 138 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 132 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 131 138 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 131 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 130 138 281 (accept_3_2 130 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 129 138 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 129 138
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 128 138 281
  (Polychromatic418967fa.accept_15_8_3_11_1_849 128 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 127 138 281 (accept_3_2 127 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  126 138 281 (Polychromatic418967fa.accept_15_6_3_11_1_848 126 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 125 138 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 125 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 138 281 (accept_3_2 124 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 123 138 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 123 138
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 138 281
  (Polychromatic418967fa.accept_7_3_5_1_1_72 122 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 121 138 281 (accept_3_2 121 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  120 138 281 (Polychromatic418967fa.accept_19_6_5_15_1_13340 120 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 119 138 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 119 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 138 281 (accept_3_2 118 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 138 281 (Polychromatic418967fa.accept_18_9_12_11_1_5642 117
  138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 138 281
  (Polychromatic418967fa.accept_7_4_5_1_1_418 116 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 138 281 (accept_3_2 115 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 138 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 114 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 138 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 113 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 138 281 (accept_3_2 112 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 138 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 111 138
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 138 281
  (Polychromatic418967fa.accept_21_5_12_8_1_6807 110 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 138 281 (accept_3_2 109 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 108 138 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 108 138 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 138 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 107 138
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 138 281 (accept_3_2 106 138
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 138 281
  (Polychromatic418967fa.accept_9_6_3_2_1_431 105 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 138 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 104 138 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 138 281 (accept_3_2 103 138 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 138 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 102 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 138 281
  (Polychromatic418967fa.accept_7_3_5_1_1_72 101 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 138 281 (accept_3_2 100 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 138 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 138 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 98 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 138 281 (accept_3_2 97 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 138 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 96 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 138 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 95 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 138 281 (accept_3_2 94 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 138 281 (Polychromatic418967fa.accept_10_3_8_1_1_182 93 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 138 281 (Polychromatic418967fa.accept_17_7_2_9_1_6396 92 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 138 281 (accept_3_2 91 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 138 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 90 138 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 138 281
  (Polychromatic418967fa.accept_9_8_3_2_1_417 89 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 138 281 (accept_3_2 88 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 138 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 138 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 86 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 138 281 (accept_3_2 85 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 138 281 (Polychromatic418967fa.accept_24_12_18_17_1_12249 84 138 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 138 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 83 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 138 281 (accept_3_2 82 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 138 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 81 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 138 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 80 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 138 281 (accept_3_2 79 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 138 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 78 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 138 281
  (Polychromatic418967fa.accept_9_5_3_2_1_171 77 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 138 281 (accept_3_2 76 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 138 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 138 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 74 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 138 281 (accept_3_2 73 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 138 281 (Polychromatic418967fa.accept_17_4_2_9_1_3896 72 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 138 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 71 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 138 281 (accept_3_2 70 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 138 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 69 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 138 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 68 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 138 281 (accept_3_2 67 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 138 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 66 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 138 281
  (Polychromatic418967fa.accept_16_1_10_9_1_4645 65 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 138 281 (accept_3_2 64 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 138 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 138 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 62 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 138 281 (accept_3_2 61 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 138 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 60 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 138 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 59 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 138 281 (accept_3_2 58 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 138 281 (Polychromatic418967fa.accept_20_17_18_1_1_8880 57 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 138 281 (Polychromatic418967fa.accept_20_16_18_1_1_8836 56 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 138 281 (accept_3_2 55 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 138 281 (Polychromatic418967fa.accept_22_10_6_17_1_17230 54
  138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 138 281
  (Polychromatic418967fa.accept_7_4_5_1_1_418 53 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 138 281 (accept_3_2 52 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 138 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 138 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 50 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 138 281 (accept_3_2 49 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 138 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 48 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 138 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 47 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 138 281 (accept_3_2 46 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 138 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 45 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 138 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 44 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 138 281 (accept_3_2 43 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 138 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 42 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 138 281
  (Polychromatic418967fa.accept_7_6_5_1_1_416 41 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 138 281 (accept_3_2 40 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 138 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 138 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 38 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 138 281 (accept_3_2 37 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 138 281 (Polychromatic418967fa.accept_15_6_3_11_1_848 36 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 138 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 138 281 (accept_3_2 34 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 138 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 33 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 138 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 32 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 138 281 (accept_3_2 31 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 138 281 (Polychromatic418967fa.accept_19_11_5_15_1_2436 30 138 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 138 281
  (Polychromatic418967fa.accept_10_9_8_1_1_1331 29 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 138 281 (accept_3_2 28 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 138 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 138 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 26 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 138 281 (accept_3_2 25 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 138 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 24 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 138 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 138 281 (accept_3_2 22 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 138 281 (Polychromatic418967fa.accept_15_6_3_11_1_848 21 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 138 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 20 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 138 281 (accept_3_2 19 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 138 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 18 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 138 281
  (Polychromatic418967fa.accept_7_3_5_1_1_72 17 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 138 281 (accept_3_2 16 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 138 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 138 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 14 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 138 281 (accept_3_2 13 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 138 281 (Polychromatic418967fa.accept_19_12_5_15_1_13338 12 138 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 138 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 11 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 138 281 (accept_3_2 10 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  138 281 (Polychromatic418967fa.accept_10_9_8_1_1_1331 9 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 138 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 8 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 138 281 (accept_3_2 7 138 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 138 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 6 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 138 281
  (Polychromatic418967fa.accept_9_5_3_2_1_171 5 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 138 281 (accept_3_2 4 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  138 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 138 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 138 281 (Polychromatic418967fa.accept_22_2_6_17_1_4686 2 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 138 281 (accept_3_2 1 138 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_one 138
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 137 281 (allA_succ_of_accept 136 137 281 (accept_3_2 136 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 135 137 281 (Polychromatic418967fa.accept_22_3_5_17_1_9702 135 137 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 134 137 281 (Polychromatic418967fa.accept_10_4_7_1_1_471
  134 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 133 137 281 (accept_3_2
  133 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 132 137 281
  (Polychromatic418967fa.accept_13_2_7_8_1_4221 132 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 131 137 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 131 137 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 130 137 281 (accept_3_2 130 137 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 129 137 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 129 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 128 137 281
  (Polychromatic418967fa.accept_19_14_4_15_1_2434 128 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 127 137 281 (accept_3_2 127 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 126 137 281 (Polychromatic418967fa.accept_10_6_7_1_1_1297 126 137 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 137 281
  (Polychromatic418967fa.accept_15_5_2_11_1_1596 125 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 124 137 281 (accept_3_2 124 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 123 137 281 (Polychromatic418967fa.accept_19_9_4_15_1_1415 123 137 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 137 281 (Polychromatic418967fa.accept_7_3_4_1_1_71
  122 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 137 281 (accept_3_2
  121 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 137 281
  (Polychromatic418967fa.accept_11_10_5_6_1_1842 120 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 119 137 281 (Polychromatic418967fa.accept_13_2_7_8_1_4221 119 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 137 281 (accept_3_2 118 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 137 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 117 137
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 137 281
  (Polychromatic418967fa.accept_10_6_7_1_1_1297 116 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 137 281 (accept_3_2 115 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 137 281 (Polychromatic418967fa.accept_10_4_7_1_1_471 114 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 137 281 (Polychromatic418967fa.accept_13_9_7_8_1_1122 113 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 137 281 (accept_3_2 112 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 137 281 (Polychromatic418967fa.accept_11_1_5_6_1_397 111 137
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 137 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 110 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 137 281 (accept_3_2 109 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 137 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 108 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 137 281 (Polychromatic418967fa.accept_13_3_7_8_1_4192 107 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 137 281 (accept_3_2 106 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 137 281 (Polychromatic418967fa.accept_13_1_7_8_1_1796 105 137
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 137 281
  (Polychromatic418967fa.accept_10_4_7_1_1_471 104 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 137 281 (accept_3_2 103 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 137 281 (Polychromatic418967fa.accept_14_4_11_1_1_940 102 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 137 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 101 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 137 281 (accept_3_2 100 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 137 281 (Polychromatic418967fa.accept_15_9_2_11_1_2391 99 137
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 137 281
  (Polychromatic418967fa.accept_11_10_5_6_1_1842 98 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 137 281 (accept_3_2 97 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 137 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 96 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 137 281 (Polychromatic418967fa.accept_15_5_2_11_1_1596 95 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 137 281 (accept_3_2 94 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 137 281 (Polychromatic418967fa.accept_13_2_7_8_1_4221 93 137
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 137 281
  (Polychromatic418967fa.accept_13_1_7_8_1_1796 92 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 137 281 (accept_3_2 91 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 137 281 (Polychromatic418967fa.accept_13_12_7_8_1_1104 90 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 137 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 89 137 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 137 281 (accept_3_2 88 137 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 137 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 87 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 137 281
  (Polychromatic418967fa.accept_10_6_7_1_1_1297 86 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 137 281 (accept_3_2 85 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 137 281 (Polychromatic418967fa.accept_10_4_7_1_1_471 84 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 137 281 (Polychromatic418967fa.accept_17_15_1_9_1_10058 83 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 137 281 (accept_3_2 82 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 137 281 (Polychromatic418967fa.accept_13_3_7_8_1_4192 81 137
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 137 281
  (Polychromatic418967fa.accept_7_3_4_1_1_71 80 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 137 281 (accept_3_2 79 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 137 281 (Polychromatic418967fa.accept_11_1_5_6_1_397 78 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 137 281 (Polychromatic418967fa.accept_13_12_7_8_1_1104 77 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 137 281 (accept_3_2 76 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 137 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 75 137 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 137 281
  (Polychromatic418967fa.accept_10_4_7_1_1_471 74 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 137 281 (accept_3_2 73 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 137 281 (Polychromatic418967fa.accept_25_22_12_6_1_13829 72 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 71 137 281 (Polychromatic418967fa.accept_17_3_1_9_1_9012 71 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 137 281 (accept_3_2 70 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 137 281 (Polychromatic418967fa.accept_15_9_2_11_1_2391 69 137
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 137 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 68 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 137 281 (accept_3_2 67 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 137 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 66 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 137 281 (Polychromatic418967fa.accept_11_10_5_6_1_1842 65 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 137 281 (accept_3_2 64 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 137 281 (Polychromatic418967fa.accept_19_6_4_15_1_2432 63 137
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 137 281
  (Polychromatic418967fa.accept_13_10_7_8_1_1794 62 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 137 281 (accept_3_2 61 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 137 281 (Polychromatic418967fa.accept_14_4_11_1_1_940 60 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 137 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 59 137 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 137 281 (accept_3_2 58 137 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 137 281 (Polychromatic418967fa.accept_26_5_7_21_1_6064 57 137 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 137 281
  (Polychromatic418967fa.accept_10_6_7_1_1_1297 56 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 137 281 (accept_3_2 55 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 137 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 54 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 137 281 (Polychromatic418967fa.accept_13_1_7_8_1_1796 53 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 137 281 (accept_3_2 52 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 137 281 (Polychromatic418967fa.accept_13_12_7_8_1_1104 51 137
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 137 281
  (Polychromatic418967fa.accept_15_5_2_11_1_1596 50 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 137 281 (accept_3_2 49 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 137 281 (Polychromatic418967fa.accept_13_9_7_8_1_1122 48 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 137 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 47 137 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 137 281 (accept_3_2 46 137 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 137 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 45 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 137 281
  (Polychromatic418967fa.accept_10_4_7_1_1_471 44 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 137 281 (accept_3_2 43 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 137 281 (Polychromatic418967fa.accept_13_3_7_8_1_4192 42 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 137 281 (Polychromatic418967fa.accept_13_2_7_8_1_4221 41 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 137 281 (accept_3_2 40 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 137 281 (Polychromatic418967fa.accept_15_9_2_11_1_2391 39 137
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 137 281
  (Polychromatic418967fa.accept_7_3_4_1_1_71 38 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 137 281 (accept_3_2 37 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 137 281 (Polychromatic418967fa.accept_10_6_7_1_1_1297 36 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 137 281 (Polychromatic418967fa.accept_13_9_7_8_1_1122 35 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 137 281 (accept_3_2 34 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 137 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 33 137 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 137 281
  (Polychromatic418967fa.accept_11_10_5_6_1_1842 32 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 137 281 (accept_3_2 31 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 137 281 (Polychromatic418967fa.accept_19_11_4_15_1_5052 30 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 137 281 (Polychromatic418967fa.accept_13_3_7_8_1_4192 29 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 137 281 (accept_3_2 28 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 137 281 (Polychromatic418967fa.accept_13_1_7_8_1_1796 27 137
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 137 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 26 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 137 281 (accept_3_2 25 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 137 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 24 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 137 281 (Polychromatic418967fa.accept_11_1_5_6_1_397 23 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 137 281 (accept_3_2 22 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 137 281 (Polychromatic418967fa.accept_11_10_5_6_1_1842 21 137
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 137 281
  (Polychromatic418967fa.accept_15_5_2_11_1_1596 20 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 137 281 (accept_3_2 19 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 137 281 (Polychromatic418967fa.accept_14_4_11_1_1_940 18 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 137 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 17 137 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 137 281 (accept_3_2 16 137 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 137 281 (Polychromatic418967fa.accept_13_2_7_8_1_4221 15 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 137 281
  (Polychromatic418967fa.accept_10_4_7_1_1_471 14 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 137 281 (accept_3_2 13 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 137 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 12 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 137 281 (Polychromatic418967fa.accept_19_11_4_15_1_5052 11 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 137 281 (accept_3_2 10 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 137 281 (Polychromatic418967fa.accept_13_9_7_8_1_1122 9 137 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 137 281
  (Polychromatic418967fa.accept_17_8_1_9_1_7738 8 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 137 281 (accept_3_2 7 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  137 281 (Polychromatic418967fa.accept_10_6_7_1_1_1297 6 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 137 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 5 137 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 137 281 (accept_3_2 4 137 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 137 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 3 137 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 137 281
  (Polychromatic418967fa.accept_13_2_7_8_1_4221 2 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 137 281 (accept_3_2 1 137 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 137
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 136 281 (allA_of_3_0 136 136 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 135 281
  (allA_succ_of_accept 134 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 134 135 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 133 135 281 (accept_3_2 133 135 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 132 135 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 132 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 131 135 281
  (Polychromatic418967fa.accept_13_1_5_8_1_207 131 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 130 135 281 (accept_3_2 130 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  129 135 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 129 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 128 135 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 128 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 135 281 (accept_3_2 127 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 126 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 126 135 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 135 281
  (Polychromatic418967fa.accept_7_6_2_1_1_214 125 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 135 281 (accept_3_2 124 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 135 281 (Polychromatic418967fa.accept_18_15_9_11_1_4371 123 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 122 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 122 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 135 281 (accept_3_2 121 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 135 281 (Polychromatic418967fa.accept_13_3_5_8_1_1099 120 135
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 135 281
  (Polychromatic418967fa.accept_10_9_5_1_1_1325 119 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 135 281 (accept_3_2 118 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 135 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 117 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 135 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 116 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 135 281 (accept_3_2 115 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 114 135 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 135 281
  (Polychromatic418967fa.accept_19_18_2_15_1_3718 113 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 112 135 281 (accept_3_2 112 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 111 135 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 111 135 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 110 135 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 135 281 (accept_3_2 109 135 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 135 281 (Polychromatic418967fa.accept_7_3_2_1_1_225
  108 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 135 281
  (Polychromatic418967fa.accept_11_8_3_6_1_1855 107 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 135 281 (accept_3_2 106 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 135 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 105 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 135 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 104 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 135 281 (accept_3_2 103 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 135 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 135 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 101 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 135 281 (accept_3_2 100 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 135 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 99 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 98 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 135 281 (accept_3_2 97 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 135 281 (Polychromatic418967fa.accept_10_6_5_1_1_482 96 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 135 281
  (Polychromatic418967fa.accept_17_10_16_9_1_5127 95 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 94 135 281 (accept_3_2 94 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 93 135 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 93 135 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 135 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 92 135 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 135 281 (accept_3_2 91 135 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 90
  135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 135 281
  (Polychromatic418967fa.accept_10_9_5_1_1_1325 89 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 135 281 (accept_3_2 88 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 135 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 87 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 86 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 135 281 (accept_3_2 85 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 135 281 (Polychromatic418967fa.accept_10_4_5_1_1_497 84 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 135 281
  (Polychromatic418967fa.accept_7_6_2_1_1_214 83 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 135 281 (accept_3_2 82 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 135 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 81 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 135 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 80 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 135 281 (accept_3_2 79 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 135 281
  (Polychromatic418967fa.accept_13_12_5_8_1_1101 77 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 135 281 (accept_3_2 76 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 135 281 (Polychromatic418967fa.accept_11_9_3_6_1_797 75 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 74 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 135 281 (accept_3_2 73 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 135 281 (Polychromatic418967fa.accept_16_8_7_9_1_7052 72 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 135 281
  (Polychromatic418967fa.accept_22_5_3_17_1_9592 71 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 135 281 (accept_3_2 70 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 135 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 69 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 135 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 68 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 135 281 (accept_3_2 67 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 135 281
  (Polychromatic418967fa.accept_19_8_2_15_1_2426 65 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 135 281 (accept_3_2 64 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 135 281 (Polychromatic418967fa.accept_11_8_3_6_1_1855 63 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 135 281 (accept_3_2 61 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 135 281 (Polychromatic418967fa.accept_21_18_9_8_1_11479 60 135 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 135 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 59 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 135 281 (accept_3_2 58 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 135 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 57 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 135 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 56 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 135 281 (accept_3_2 55 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 135 281
  (Polychromatic418967fa.accept_11_9_3_6_1_797 53 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 135 281 (accept_3_2 52 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 135 281 (Polychromatic418967fa.accept_13_12_5_8_1_1101 51 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 135 281 (accept_3_2 49 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 135 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 48 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 135 281
  (Polychromatic418967fa.accept_17_13_16_9_1_5128 47 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 135 281 (accept_3_2 46 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 135 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 45 135 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 135 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 44 135 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 135 281 (accept_3_2 43 135 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 42
  135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 135 281
  (Polychromatic418967fa.accept_7_6_2_1_1_214 41 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 135 281 (accept_3_2 40 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 135 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 39 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 135 281 (accept_3_2 37 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 135 281 (Polychromatic418967fa.accept_10_6_5_1_1_482 36 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 135 281
  (Polychromatic418967fa.accept_16_3_7_9_1_3474 35 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 135 281 (accept_3_2 34 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 135 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 33 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 135 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 32 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 135 281 (accept_3_2 31 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 135 281
  (Polychromatic418967fa.accept_10_9_5_1_1_1325 29 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 135 281 (accept_3_2 28 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 135 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 27 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 135 281 (accept_3_2 25 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 135 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 24 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 135 281
  (Polychromatic418967fa.accept_13_10_5_8_1_2555 23 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 135 281 (accept_3_2 22 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 135 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 21 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 135 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 20 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 135 281 (accept_3_2 19 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 135 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 135 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 17 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 135 281 (accept_3_2 16 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 135 281 (Polychromatic418967fa.accept_18_15_9_11_1_4371 15 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 14 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 135 281 (accept_3_2 13 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 135 281 (Polychromatic418967fa.accept_13_12_5_8_1_1101 12 135 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 135 281
  (Polychromatic418967fa.accept_19_11_2_15_1_5062 11 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 10 135 281 (accept_3_2 10 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 135 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 9 135 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 135 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 8 135 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 135 281 (accept_3_2 7 135 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 6
  135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 135 281
  (Polychromatic418967fa.accept_20_5_15_1_1_7278 5 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 135 281 (accept_3_2 4 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  135 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 3 135 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 135 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 135 281 (accept_3_2 1 135 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 135
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 134 281 (allA_succ_of_accept 133 134 281 (accept_3_2 133 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 132 134 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 132 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 131 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 131 134
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 130 134 281 (accept_3_2 130 134
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 129 134 281
  (Polychromatic418967fa.accept_6_3_2_5_1_32 129 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 128 134 281 (Polychromatic418967fa.accept_12_8_2_5_1_844 128 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 134 281 (accept_3_2 127 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 126 134 281 (Polychromatic418967fa.accept_13_9_4_8_1_1752 126 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 134 281
  (Polychromatic418967fa.accept_10_5_4_1_1_842 125 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 134 281 (accept_3_2 124 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 123 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 134 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 122 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 134 281 (accept_3_2 121 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 134 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 120 134
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 134 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 119 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 134 281 (accept_3_2 118 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 134 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 117 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 134 281 (Polychromatic418967fa.accept_12_8_2_5_1_844 116 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 134 281 (accept_3_2 115 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 134 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 114 134
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 134 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 113 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 134 281 (accept_3_2 112 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 111 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 134 281 (Polychromatic418967fa.accept_20_10_14_1_1_5868 110 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 134 281 (accept_3_2 109 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 134 281 (Polychromatic418967fa.accept_15_3_14_11_1_1579 108
  134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 134 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 107 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 134 281 (accept_3_2 106 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 134 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 105 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 134 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 104 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 134 281 (accept_3_2 103 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 134 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 102 134
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 134 281
  (Polychromatic418967fa.accept_13_10_4_8_1_2570 101 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 134 281 (accept_3_2 100 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 134 281 (Polychromatic418967fa.accept_16_2_6_9_1_3473 98 134
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 134 281 (accept_3_2 97 134
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 134 281
  (Polychromatic418967fa.accept_9_6_8_2_1_410 96 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 95 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 134 281 (accept_3_2 94 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 134 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 134 281 (Polychromatic418967fa.accept_11_4_2_6_1_389
  92 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 134 281 (accept_3_2 91
  134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 134 281
  (Polychromatic418967fa.accept_13_12_4_8_1_1120 90 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 134 281 (Polychromatic418967fa.accept_13_11_4_8_1_1098 89 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 134 281 (accept_3_2 88 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 134 281 (Polychromatic418967fa.accept_9_5_8_2_1_409
  86 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 134 281 (accept_3_2 85
  134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 134 281
  (Polychromatic418967fa.accept_9_3_8_2_1_162 84 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 83 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 134 281 (accept_3_2 82 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 134 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 134 281 (Polychromatic418967fa.accept_12_8_2_5_1_844
  80 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 134 281 (accept_3_2 79
  134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 134 281
  (Polychromatic418967fa.accept_9_6_8_2_1_410 78 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 134 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 77 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 134 281 (accept_3_2 76 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 134 281 (Polychromatic418967fa.accept_13_9_4_8_1_1752
  74 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 134 281 (accept_3_2 73
  134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 134 281
  (Polychromatic418967fa.accept_14_2_8_1_1_1647 72 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 134 281 (accept_3_2 70 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 134 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 134 281 (Polychromatic418967fa.accept_9_5_8_2_1_409
  68 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 134 281 (accept_3_2 67
  134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 134 281
  (Polychromatic418967fa.accept_9_3_8_2_1_162 66 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 134 281 (Polychromatic418967fa.accept_10_5_4_1_1_842 65 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 134 281 (accept_3_2 64 134 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 134 281
  (Polychromatic418967fa.accept_13_10_4_8_1_2570 62 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 134 281 (accept_3_2 61 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 134 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 60 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 134 281 (accept_3_2 58 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 134 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 134 281
  (Polychromatic418967fa.accept_12_8_2_5_1_844 56 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 134 281 (accept_3_2 55 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 134 281 (Polychromatic418967fa.accept_19_16_1_15_1_6416 54 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 134 281 (Polychromatic418967fa.accept_20_13_14_1_1_5869 53 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 134 281 (accept_3_2 52 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 134 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 134 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 50 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 134 281 (accept_3_2 49 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 134 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 48 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 134 281 (accept_3_2 46 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 134 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 134 281
  (Polychromatic418967fa.accept_12_8_2_5_1_844 44 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 134 281 (accept_3_2 43 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 134 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 42 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 134 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 41 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 134 281 (accept_3_2 40 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 134 281
  (Polychromatic418967fa.accept_13_12_4_8_1_1120 38 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 134 281 (accept_3_2 37 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 134 281 (Polychromatic418967fa.accept_13_10_4_8_1_2570 36 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 35 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 134 281 (accept_3_2 34 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 134 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 134 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 32 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 134 281 (accept_3_2 31 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 134 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 30 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 134 281 (Polychromatic418967fa.accept_16_13_6_9_1_2561 29 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 134 281 (accept_3_2 28 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 134 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 134 281
  (Polychromatic418967fa.accept_11_4_2_6_1_389 26 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 134 281 (accept_3_2 25 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 134 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 24 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 23 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 134 281 (accept_3_2 22 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 134 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 134 281
  (Polychromatic418967fa.accept_12_8_2_5_1_844 20 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 134 281 (accept_3_2 19 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 134 281 (Polychromatic418967fa.accept_15_3_14_11_1_1579 18 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 134 281 (Polychromatic418967fa.accept_10_7_4_1_1_1319 17 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 134 281 (accept_3_2 16 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 134 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 134 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 14 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 134 281 (accept_3_2 13 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 134 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 12 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 11 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 134 281 (accept_3_2 10 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 134 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 134 281
  (Polychromatic418967fa.accept_12_8_2_5_1_844 8 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 134 281 (accept_3_2 7 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  134 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 6 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 134 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 5 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 134 281 (accept_3_2 4 134 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 134 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 134 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 134 281
  (Polychromatic418967fa.accept_14_2_8_1_1_1647 2 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 134 281 (accept_3_2 1 134 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 134
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 133 281 (allA_of_3_0 133 133 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 132 281
  (allA_succ_of_accept 131 132 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 131 132 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 130 132 281 (accept_3_2 130 132 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 129 132 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 129 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 128 132 281
  (Polychromatic418967fa.accept_7_2_6_1_1_73 128 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 127 132 281 (accept_3_2 127 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  126 132 281 (Polychromatic418967fa.accept_10_6_2_1_1_494 126 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 125 132 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 125 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 132 281 (accept_3_2 124 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 123 132 281 (Polychromatic418967fa.accept_10_3_2_1_1_839 123 132
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 132 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 122 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 121 132 281 (accept_3_2 121 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  120 132 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 120 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 119 132 281 (Polychromatic418967fa.accept_10_9_2_1_1_840 119 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 132 281 (accept_3_2 118 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 132 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 117 132
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 132 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 116 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 132 281 (accept_3_2 115 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 132 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 114 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 132 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 113 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 132 281 (accept_3_2 112 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 132 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 111 132
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 132 281
  (Polychromatic418967fa.accept_7_5_6_1_1_407 110 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 132 281 (accept_3_2 109 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 132 281 (Polychromatic418967fa.accept_16_12_4_9_1_4633 108 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 107 132 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 107 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 132 281 (accept_3_2 106 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 132 281 (Polychromatic418967fa.accept_14_7_6_1_1_1656 105 132
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 132 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 104 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 132 281 (accept_3_2 103 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 132 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 102 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 132 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 101 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 132 281 (accept_3_2 100 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 132 281 (Polychromatic418967fa.accept_10_9_2_1_1_840 99 132
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 132 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 98 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 132 281 (accept_3_2 97 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 132 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 96 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 132 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 95 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 132 281 (accept_3_2 94 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 132 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 93 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 132 281
  (Polychromatic418967fa.accept_16_12_4_9_1_4633 92 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 132 281 (accept_3_2 91 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 132 281 (Polychromatic418967fa.accept_17_5_13_9_1_9018 90 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 132 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 89 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 132 281 (accept_3_2 88 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 132 281 (Polychromatic418967fa.accept_18_15_6_11_1_5651 87 132 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 132 281
  (Polychromatic418967fa.accept_7_2_6_1_1_73 86 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 132 281 (accept_3_2 85 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 132 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 84 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 132 281 (Polychromatic418967fa.accept_10_3_2_1_1_839 83 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 132 281 (accept_3_2 82 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 132 281 (Polychromatic418967fa.accept_23_12_17_5_1_17256 81
  132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 132 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 80 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 132 281 (accept_3_2 79 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 132 281 (Polychromatic418967fa.accept_16_14_4_9_1_1646 78 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 132 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 77 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 132 281 (accept_3_2 76 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 132 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 75 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 132 281
  (Polychromatic418967fa.accept_15_14_12_11_1_1572 74 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 132 281 (accept_3_2 73 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 132 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 72 132 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 132 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 71 132 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 132 281 (accept_3_2 70 132 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 132 281 (Polychromatic418967fa.accept_8_5_4_1_1_111
  69 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 132 281
  (Polychromatic418967fa.accept_7_5_6_1_1_407 68 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 132 281 (accept_3_2 67 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 132 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 66 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 132 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 65 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 132 281 (accept_3_2 64 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 132 281 (Polychromatic418967fa.accept_10_3_2_1_1_839 63 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 132 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 62 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 132 281 (accept_3_2 61 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 132 281 (Polychromatic418967fa.accept_16_12_4_9_1_4633 60 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 132 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 59 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 132 281 (accept_3_2 58 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 132 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 57 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 132 281
  (Polychromatic418967fa.accept_10_6_2_1_1_494 56 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 132 281 (accept_3_2 55 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 132 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 54 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 132 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 53 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 132 281 (accept_3_2 52 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 132 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 51 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 132 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 50 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 132 281 (accept_3_2 49 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 132 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 48 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 132 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 47 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 132 281 (accept_3_2 46 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 132 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 45 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 132 281
  (Polychromatic418967fa.accept_7_2_6_1_1_73 44 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 132 281 (accept_3_2 43 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 132 281 (Polychromatic418967fa.accept_19_4_18_15_1_7899 42 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 132 281 (Polychromatic418967fa.accept_9_5_6_2_1_161 41 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 132 281 (accept_3_2 40 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 132 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 39 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 132 281
  (Polychromatic418967fa.accept_15_8_12_11_1_1570 38 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 132 281 (accept_3_2 37 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 132 281 (Polychromatic418967fa.accept_10_6_2_1_1_494 36 132 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 132 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 35 132 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 132 281 (accept_3_2 34 132 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 132 281 (Polychromatic418967fa.accept_7_5_6_1_1_407
  33 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 132 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 32 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 132 281 (accept_3_2 31 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 132 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 30 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 132 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 29 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 132 281 (accept_3_2 28 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 27 132 281 (Polychromatic418967fa.accept_16_11_4_9_1_851 27 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 132 281
  (Polychromatic418967fa.accept_7_5_6_1_1_407 26 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 132 281 (accept_3_2 25 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 132 281 (Polychromatic418967fa.accept_16_8_4_9_1_4666 24 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 132 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 23 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 132 281 (accept_3_2 22 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 132 281 (Polychromatic418967fa.accept_8_5_4_1_1_111 21 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 132 281
  (Polychromatic418967fa.accept_13_7_2_8_1_1746 20 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 132 281 (accept_3_2 19 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 132 281 (Polychromatic418967fa.accept_23_18_17_5_1_17255 18 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 17 132 281 (Polychromatic418967fa.accept_9_8_6_2_1_744 17 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 132 281 (accept_3_2 16 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 132 281 (Polychromatic418967fa.accept_18_15_6_11_1_5651 15 132
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 132 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 14 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 132 281 (accept_3_2 13 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 132 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 132 281 (Polychromatic418967fa.accept_16_11_4_9_1_851 11 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 132 281 (accept_3_2 10 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 132 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 9 132 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 132 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 8 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 132 281 (accept_3_2 7 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  132 281 (Polychromatic418967fa.accept_10_6_2_1_1_494 6 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 132 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 5 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 132 281 (accept_3_2 4 132 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 132 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 3 132 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 132 281
  (Polychromatic418967fa.accept_7_2_6_1_1_73 2 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 132 281 (accept_3_2 1 132 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 132
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 131 281 (allA_succ_of_accept 130 131 281 (accept_3_2 130 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 129 131 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 129 131 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 128 131 281 (Polychromatic418967fa.accept_13_11_1_8_1_1776 128
  131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 131 281 (accept_3_2 127
  131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 126 131 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 126 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 125 131 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 125 131 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 131 281 (accept_3_2 124 131 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 123 131 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 123 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 131 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 122 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 121 131 281 (accept_3_2 121 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  120 131 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 120 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 119 131 281 (Polychromatic418967fa.accept_16_7_3_9_1_2557 119 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 131 281 (accept_3_2 118 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 131 281 (Polychromatic418967fa.accept_19_3_17_15_1_6459 117
  131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 131 281
  (Polychromatic418967fa.accept_7_4_5_1_1_418 116 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 131 281 (accept_3_2 115 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 114 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 131 281 (Polychromatic418967fa.accept_13_9_1_8_1_1742 113 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 131 281 (accept_3_2 112 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 131 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 111 131
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 131 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 110 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 131 281 (accept_3_2 109 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 131 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 108 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 131 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 107 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 131 281 (accept_3_2 106 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 131 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 105 131
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 131 281
  (Polychromatic418967fa.accept_7_6_5_1_1_416 104 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 131 281 (accept_3_2 103 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 131 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 101 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 131 281 (accept_3_2 100 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 131 281 (Polychromatic418967fa.accept_17_14_12_9_1_2774 99 131
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 131 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 98 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 131 281 (accept_3_2 97 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 131 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 96 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 131 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 95 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 131 281 (accept_3_2 94 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 131 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 93 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 131 281
  (Polychromatic418967fa.accept_16_12_3_9_1_5886 92 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 131 281 (accept_3_2 91 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 131 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 89 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 131 281 (accept_3_2 88 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 131 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 87 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 131 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 86 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 131 281 (accept_3_2 85 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 131 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 84 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 131 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 83 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 131 281 (accept_3_2 82 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 131 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 81 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 131 281
  (Polychromatic418967fa.accept_7_3_5_1_1_72 80 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 131 281 (accept_3_2 79 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 131 281 (Polychromatic418967fa.accept_13_12_1_8_1_1779 77 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 131 281 (accept_3_2 76 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 131 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 75 131 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 131 281
  (Polychromatic418967fa.accept_4_2_3_1_1_2 74 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 131 281 (accept_3_2 73 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 131 281 (Polychromatic418967fa.accept_13_7_1_8_1_1778 72 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 131 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 71 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 131 281 (accept_3_2 70 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 131 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 69 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 131 281
  (Polychromatic418967fa.accept_18_14_5_11_1_5676 68 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 67 131 281 (accept_3_2 67 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 131 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 131 281 (Polychromatic418967fa.accept_17_14_12_9_1_2774 65 131
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 131 281 (accept_3_2 64 131
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 131 281
  (Polychromatic418967fa.accept_13_11_1_8_1_1776 63 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 131 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 131 281 (accept_3_2 61 131 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 131 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 60 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 131 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 59
  131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 131 281 (accept_3_2 58
  131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 131 281
  (Polychromatic418967fa.accept_9_3_5_2_1_28 57 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 131 281 (Polychromatic418967fa.accept_17_5_12_9_1_10091 56 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 131 281 (accept_3_2 55 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 131 281
  (Polychromatic418967fa.accept_7_4_5_1_1_418 53 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 131 281 (accept_3_2 52 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 131 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 51 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 131 281 (accept_3_2 49 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 131 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 48 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 131 281
  (Polychromatic418967fa.accept_20_7_11_1_1_5840 47 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 131 281 (accept_3_2 46 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 131 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 45 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 131 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 44 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 131 281 (accept_3_2 43 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 131 281
  (Polychromatic418967fa.accept_7_6_5_1_1_416 41 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 131 281 (accept_3_2 40 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 131 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 39 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 131 281 (accept_3_2 37 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 131 281 (Polychromatic418967fa.accept_20_16_11_1_1_10407 36 131 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 131 281
  (Polychromatic418967fa.accept_9_8_5_2_1_422 35 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 131 281 (accept_3_2 34 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 131 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 33 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 131 281 (Polychromatic418967fa.accept_7_4_5_1_1_418 32 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 131 281 (accept_3_2 31 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 131 281
  (Polychromatic418967fa.accept_19_10_17_15_1_6412 29 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 131 281 (accept_3_2 28 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 131 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 27 131 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 131 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 131 281 (accept_3_2 25 131 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 131 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 24
  131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 131 281
  (Polychromatic418967fa.accept_16_7_3_9_1_2557 23 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 131 281 (accept_3_2 22 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 131 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 21 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 131 281 (Polychromatic418967fa.accept_7_6_5_1_1_416 20 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 131 281 (accept_3_2 19 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 131 281
  (Polychromatic418967fa.accept_7_3_5_1_1_72 17 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 131 281 (accept_3_2 16 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 131 281 (Polychromatic418967fa.accept_9_6_5_2_1_421 15 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 14 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 131 281 (accept_3_2 13 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 131 281 (Polychromatic418967fa.accept_9_3_5_2_1_28 12 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 131 281
  (Polychromatic418967fa.accept_7_4_5_1_1_418 11 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 131 281 (accept_3_2 10 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  131 281 (Polychromatic418967fa.accept_13_9_1_8_1_1742 9 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 131 281 (Polychromatic418967fa.accept_9_8_5_2_1_422 8 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 131 281 (accept_3_2 7 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 131 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 131 281
  (Polychromatic418967fa.accept_11_5_10_6_1_793 5 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 131 281 (accept_3_2 4 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  131 281 (Polychromatic418967fa.accept_7_3_5_1_1_72 3 131 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 131 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 131 281 (accept_3_2 1 131 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 131
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 130 281 (allA_of_3_0 130 130 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 129 281
  (allA_succ_of_accept 128 129 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 128 129 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 127 129 281 (accept_3_2 127 129 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 126 129 281 (Polychromatic418967fa.accept_13_9_12_8_1_570 126 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 129 281
  (Polychromatic418967fa.accept_9_8_3_2_1_417 125 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 129 281 (accept_3_2 124 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  123 129 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 123 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 129 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 122 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 129 281 (accept_3_2 121 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 129 281 (Polychromatic418967fa.accept_16_8_1_9_1_847 120 129
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 129 281
  (Polychromatic418967fa.accept_21_14_3_8_1_3806 119 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 118 129 281 (accept_3_2 118 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 117 129 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 117 129 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 129 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 116 129
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 129 281 (accept_3_2 115 129
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 129 281
  (Polychromatic418967fa.accept_7_2_3_1_1_10 114 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 129 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 113 129 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 129 281 (accept_3_2 112 129 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 129 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 111 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 110 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 129 281 (accept_3_2 109 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 129 281 (Polychromatic418967fa.accept_10_8_9_1_1_189 108 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 129 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 107 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 129 281 (accept_3_2 106 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 129 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 105 129
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 104 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 129 281 (accept_3_2 103 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 129 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 102 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 129 281 (Polychromatic418967fa.accept_13_10_12_8_1_2550 101 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 129 281 (accept_3_2 100 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 129 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 99 129
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 98 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 129 281 (accept_3_2 97 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 129 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 96 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 129 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 95 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 129 281 (accept_3_2 94 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 129 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 93 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 92 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 129 281 (accept_3_2 91 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 129 281 (Polychromatic418967fa.accept_16_10_1_9_1_4622 90 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 129 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 89 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 129 281 (accept_3_2 88 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 129 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 87 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 86 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 129 281 (accept_3_2 85 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 129 281 (Polychromatic418967fa.accept_17_16_10_9_1_11361 84 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 83 129 281 (Polychromatic418967fa.accept_13_5_12_8_1_198 83 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 129 281 (accept_3_2 82 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 129 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 81 129 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 80 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 129 281 (accept_3_2 79 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 129 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 78 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 129 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 77 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 129 281 (accept_3_2 76 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 75 129 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 75 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 74 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 129 281 (accept_3_2 73 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 129 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 72 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 129 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 71 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 129 281 (accept_3_2 70 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 69 129 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 69 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 68 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 129 281 (accept_3_2 67 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 129 281 (Polychromatic418967fa.accept_13_1_12_8_1_1818 66 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 129 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 65 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 129 281 (accept_3_2 64 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 129 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 63 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 62 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 129 281 (accept_3_2 61 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 129 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 60 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 129 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 59 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 129 281 (accept_3_2 58 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 129 281 (Polychromatic418967fa.accept_13_5_12_8_1_198 57 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 56 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 129 281 (accept_3_2 55 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 129 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 54 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 129 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 53 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 129 281 (accept_3_2 52 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 129 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 51 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 50 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 129 281 (accept_3_2 49 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 129 281 (Polychromatic418967fa.accept_10_8_9_1_1_189 48 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 129 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 47 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 129 281 (accept_3_2 46 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 129 281 (Polychromatic418967fa.accept_10_5_9_1_1_187 45 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 44 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 129 281 (accept_3_2 43 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 129 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 42 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 129 281 (Polychromatic418967fa.accept_9_5_3_2_1_171 41 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 129 281 (accept_3_2 40 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 129 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 39 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 38 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 129 281 (accept_3_2 37 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 129 281 (Polychromatic418967fa.accept_11_3_8_6_1_788 36 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 129 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 35 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 129 281 (accept_3_2 34 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 33 129 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 33 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 32 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 129 281 (accept_3_2 31 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 129 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 30 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 129 281 (Polychromatic418967fa.accept_16_13_1_9_1_2597 29 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 129 281 (accept_3_2 28 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 129 281 (Polychromatic418967fa.accept_12_3_9_5_1_853 27 129
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 26 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 129 281 (accept_3_2 25 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 129 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 24 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 129 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 23 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 129 281 (accept_3_2 22 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 129 281 (Polychromatic418967fa.accept_15_6_9_11_1_858 21 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 20 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 129 281 (accept_3_2 19 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 129 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 18 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 129 281 (Polychromatic418967fa.accept_9_8_3_2_1_417 17 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 129 281 (accept_3_2 16 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 129 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 15 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 14 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 129 281 (accept_3_2 13 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 129 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 12 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 129 281 (Polychromatic418967fa.accept_7_4_3_1_1_87 11 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 129 281 (accept_3_2 10 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 129 281 (Polychromatic418967fa.accept_7_2_3_1_1_10 9 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 8 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 129 281 (accept_3_2 7 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  129 281 (Polychromatic418967fa.accept_9_6_3_2_1_431 6 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 129 281 (Polychromatic418967fa.accept_7_5_3_1_1_424 5 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 129 281 (accept_3_2 4 129 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 129 281 (Polychromatic418967fa.accept_11_3_8_6_1_788 3 129 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 129 281
  (Polychromatic418967fa.accept_6_2_3_5_1_26 2 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 129 281 (accept_3_2 1 129 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 129
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 128 281 (allA_succ_of_accept 127 128 281 (accept_3_2 127 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 126 128 281 (Polychromatic418967fa.accept_13_9_11_8_1_195 126 128 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 128 281 (Polychromatic418967fa.accept_7_6_2_1_1_214
  125 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 128 281 (accept_3_2
  124 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 123 128 281
  (Polychromatic418967fa.accept_6_3_2_5_1_32 123 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 122 128 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 122 128 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 128 281 (accept_3_2 121 128 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 120 128 281 (Polychromatic418967fa.accept_13_3_11_8_1_1094 120 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 128 281
  (Polychromatic418967fa.accept_10_9_8_1_1_1331 119 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 128 281 (accept_3_2 118 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 117 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 128 281 (Polychromatic418967fa.accept_27_8_20_11_1_17254 116 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 128 281 (accept_3_2 115 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 128 281 (Polychromatic418967fa.accept_13_10_11_8_1_1770 114
  128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 128 281
  (Polychromatic418967fa.accept_10_3_8_1_1_182 113 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 128 281 (accept_3_2 112 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 111 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 128 281 (Polychromatic418967fa.accept_12_2_8_5_1_408 110 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 128 281 (accept_3_2 109 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 128 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 108 128
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 128 281
  (Polychromatic418967fa.accept_13_3_11_8_1_1094 107 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 106 128 281 (accept_3_2 106 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 105 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 105 128 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 128 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 104 128
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 128 281 (accept_3_2 103 128
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 128 281
  (Polychromatic418967fa.accept_15_12_8_11_1_4383 102 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 128 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 101 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 128 281 (accept_3_2 100 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 99 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 128 281
  (Polychromatic418967fa.accept_12_2_8_5_1_408 98 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 128 281 (accept_3_2 97 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 128 281 (Polychromatic418967fa.accept_19_1_14_15_1_3704 96 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 128 281 (Polychromatic418967fa.accept_13_4_11_8_1_1768 95 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 128 281 (accept_3_2 94 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 93 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 128 281
  (Polychromatic418967fa.accept_13_1_11_8_1_2562 92 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 128 281 (accept_3_2 91 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 128 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 90 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 128 281 (Polychromatic418967fa.accept_10_9_8_1_1_1331 89 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 128 281 (accept_3_2 88 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 87 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 128 281
  (Polychromatic418967fa.accept_12_2_8_5_1_408 86 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 128 281 (accept_3_2 85 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 128 281 (Polychromatic418967fa.accept_13_6_11_8_1_1111 84 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 128 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 83 128 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 128 281 (accept_3_2 82 128 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 81 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 128 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 80 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 128 281 (accept_3_2 79 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 128 281 (Polychromatic418967fa.accept_11_1_7_6_1_378 78 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 128 281 (Polychromatic418967fa.accept_19_1_14_15_1_3704 77 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 128 281 (accept_3_2 76 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 75 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 128 281
  (Polychromatic418967fa.accept_12_2_8_5_1_408 74 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 128 281 (accept_3_2 73 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 128 281 (Polychromatic418967fa.accept_15_12_8_11_1_4383 72 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 128 281 (Polychromatic418967fa.accept_13_6_11_8_1_1111 71 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 128 281 (accept_3_2 70 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 69 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 128 281
  (Polychromatic418967fa.accept_13_3_11_8_1_1094 68 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 128 281 (accept_3_2 67 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 128 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 66 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 128 281 (Polychromatic418967fa.accept_15_5_8_11_1_2350 65 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 128 281 (accept_3_2 64 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 63 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 128 281
  (Polychromatic418967fa.accept_7_6_2_1_1_214 62 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 128 281 (accept_3_2 61 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 128 281 (Polychromatic418967fa.accept_22_16_18_17_1_15767 60 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 59 128 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 59 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 128 281 (accept_3_2 58 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 57 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 128 281
  (Polychromatic418967fa.accept_11_1_7_6_1_378 56 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 128 281 (accept_3_2 55 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 128 281 (Polychromatic418967fa.accept_22_10_18_17_1_1830 54 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 53 128 281 (Polychromatic418967fa.accept_10_3_8_1_1_182 53 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 128 281 (accept_3_2 52 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 51 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 128 281
  (Polychromatic418967fa.accept_12_2_8_5_1_408 50 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 128 281 (accept_3_2 49 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 128 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 48 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 128 281 (Polychromatic418967fa.accept_20_7_8_1_1_5856 47 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 128 281 (accept_3_2 46 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 45 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 128 281
  (Polychromatic418967fa.accept_23_21_13_5_1_17253 44 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 128 281 (accept_3_2 43 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 128 281 (Polychromatic418967fa.accept_13_3_11_8_1_1094 42 128 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 128 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 41 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 128 281 (accept_3_2 40 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 39
  128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 128 281
  (Polychromatic418967fa.accept_7_3_2_1_1_225 38 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 128 281 (accept_3_2 37 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 128 281 (Polychromatic418967fa.accept_13_10_11_8_1_1770 36 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 128 281 (Polychromatic418967fa.accept_13_9_11_8_1_195 35 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 128 281 (accept_3_2 34 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 33 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 128 281
  (Polychromatic418967fa.accept_13_6_11_8_1_1111 32 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 128 281 (accept_3_2 31 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 128 281 (Polychromatic418967fa.accept_13_4_11_8_1_1768 30 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 128 281 (Polychromatic418967fa.accept_10_9_8_1_1_1331 29 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 128 281 (accept_3_2 28 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 27 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 128 281
  (Polychromatic418967fa.accept_12_2_8_5_1_408 26 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 128 281 (accept_3_2 25 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 128 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 24 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 128 281 (Polychromatic418967fa.accept_10_3_8_1_1_182 23 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 128 281 (accept_3_2 22 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 21 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 128 281
  (Polychromatic418967fa.accept_7_6_2_1_1_214 20 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 128 281 (accept_3_2 19 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 128 281 (Polychromatic418967fa.accept_15_3_8_11_1_4386 18 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 128 281 (Polychromatic418967fa.accept_7_3_2_1_1_225 17 128 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 128 281 (accept_3_2 16 128 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 15 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 128 281
  (Polychromatic418967fa.accept_12_2_8_5_1_408 14 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 128 281 (accept_3_2 13 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 128 281 (Polychromatic418967fa.accept_11_1_7_6_1_378 12 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 128 281 (Polychromatic418967fa.accept_19_11_14_15_1_9276 11 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 128 281 (accept_3_2 10 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 9 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 128 281
  (Polychromatic418967fa.accept_14_8_2_1_1_1652 8 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 128 281 (accept_3_2 7 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  128 281 (Polychromatic418967fa.accept_7_6_2_1_1_214 6 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 128 281 (Polychromatic418967fa.accept_15_5_8_11_1_2350 5 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 128 281 (accept_3_2 4 128 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 128 281 (Polychromatic418967fa.accept_6_3_2_5_1_32 3 128 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 128 281
  (Polychromatic418967fa.accept_12_2_8_5_1_408 2 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 128 281 (accept_3_2 1 128 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 128
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 127 281 (allA_of_3_0 127 127 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 126 281
  (allA_succ_of_accept 125 126 281 (Polychromatic418967fa.accept_10_5_6_1_1_836 125 126 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 126 281 (accept_3_2 124 126 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 123 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 123 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 126 281
  (Polychromatic418967fa.accept_10_2_6_1_1_1296 122 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 121 126 281 (accept_3_2 121 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  120 126 281 (Polychromatic418967fa.accept_11_10_5_6_1_1842 120 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 119 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 119 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 126 281 (accept_3_2 118 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 126 281 (Polychromatic418967fa.accept_10_7_6_1_1_486 117 126
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 126 281
  (Polychromatic418967fa.accept_13_12_9_8_1_2595 116 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 115 126 281 (accept_3_2 115 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 114 126 281 (Polychromatic418967fa.accept_15_9_6_11_1_1586 114 126 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 126 281
  (Polychromatic418967fa.accept_19_18_12_15_1_9288 113 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 112 126 281 (accept_3_2 112 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 111 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 111 126 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 126 281 (Polychromatic418967fa.accept_15_5_6_11_1_854 110 126
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 126 281 (accept_3_2 109 126
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 126 281
  (Polychromatic418967fa.accept_13_4_9_8_1_1736 108 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 107 126 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 126 281 (accept_3_2 106 126 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 126 281 (Polychromatic418967fa.accept_10_5_6_1_1_836 105 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 126 281
  (Polychromatic418967fa.accept_17_2_7_9_1_2796 104 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 126 281 (accept_3_2 103 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 126 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 102 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 126 281 (Polychromatic418967fa.accept_16_5_14_9_1_2572 101 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 126 281 (accept_3_2 100 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 126 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 126 281
  (Polychromatic418967fa.accept_11_10_5_6_1_1842 98 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 126 281 (accept_3_2 97 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 126 281 (Polychromatic418967fa.accept_20_16_6_1_1_7270 96 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 95 126 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 126 281 (accept_3_2 94 126 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 126 281 (Polychromatic418967fa.accept_15_3_6_11_1_855 93 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 126 281
  (Polychromatic418967fa.accept_10_2_6_1_1_1296 92 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 126 281 (accept_3_2 91 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 126 281 (Polychromatic418967fa.accept_13_12_9_8_1_2595 90 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 126 281 (Polychromatic418967fa.accept_11_1_5_6_1_397 89 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 126 281 (accept_3_2 88 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 126 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 126 281
  (Polychromatic418967fa.accept_23_17_11_5_1_9195 86 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 85 126 281 (accept_3_2 85 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 126 281 (Polychromatic418967fa.accept_15_9_6_11_1_1586 84 126 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 83 126 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 126 281 (accept_3_2 82 126 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 126 281 (Polychromatic418967fa.accept_13_3_9_8_1_4202
  81 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 126 281
  (Polychromatic418967fa.accept_15_5_6_11_1_854 80 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 79 126 281 (accept_3_2 79 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  78 126 281 (Polychromatic418967fa.accept_11_1_5_6_1_397 78 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 126 281 (Polychromatic418967fa.accept_10_7_6_1_1_486 77 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 126 281 (accept_3_2 76 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 126 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 126 281
  (Polychromatic418967fa.accept_19_17_12_15_1_11981 74 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 73 126 281 (accept_3_2 73 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 126 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 72 126 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 71 126 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 126 281 (accept_3_2 70 126 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 126 281 (Polychromatic418967fa.accept_13_4_9_8_1_1736
  69 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 126 281
  (Polychromatic418967fa.accept_13_3_9_8_1_4202 68 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 126 281 (accept_3_2 67 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 126 281 (Polychromatic418967fa.accept_13_1_9_8_1_1734 66 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 126 281 (Polychromatic418967fa.accept_10_5_6_1_1_836 65 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 126 281 (accept_3_2 64 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 126 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 126 281
  (Polychromatic418967fa.accept_10_2_6_1_1_1296 62 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 126 281 (accept_3_2 61 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 126 281 (Polychromatic418967fa.accept_19_3_12_15_1_568 60 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 59 126 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 126 281 (accept_3_2 58 126 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 126 281 (Polychromatic418967fa.accept_10_7_6_1_1_486 57 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 126 281
  (Polychromatic418967fa.accept_11_1_5_6_1_397 56 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 126 281 (accept_3_2 55 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 126 281 (Polychromatic418967fa.accept_11_10_5_6_1_1842 54 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 126 281 (Polychromatic418967fa.accept_13_1_9_8_1_1734 53 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 126 281 (accept_3_2 52 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 126 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 126 281
  (Polychromatic418967fa.accept_13_11_9_8_1_1125 50 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 126 281 (accept_3_2 49 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 126 281 (Polychromatic418967fa.accept_15_3_6_11_1_855 48 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 47 126 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 126 281 (accept_3_2 46 126 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 126 281 (Polychromatic418967fa.accept_10_5_6_1_1_836 45 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 126 281
  (Polychromatic418967fa.accept_19_6_12_15_1_7895 44 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 126 281 (accept_3_2 43 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 126 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 42 126 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 126 281 (Polychromatic418967fa.accept_19_3_12_15_1_568 41 126
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 126 281 (accept_3_2 40 126
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 126 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 126 281 (Polychromatic418967fa.accept_13_12_9_8_1_2595 38 126 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 126 281 (accept_3_2 37 126 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 126 281 (Polychromatic418967fa.accept_16_4_14_9_1_4657 36 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 126 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 35 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 126 281 (accept_3_2 34 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 126 281 (Polychromatic418967fa.accept_13_7_9_8_1_188 33 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 126 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 32 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 126 281 (accept_3_2 31 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 126 281 (Polychromatic418967fa.accept_13_4_9_8_1_1736 30 126
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 126 281
  (Polychromatic418967fa.accept_13_3_9_8_1_4202 29 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 126 281 (accept_3_2 28 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 126 281 (Polychromatic418967fa.accept_19_7_12_15_1_13329 26 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 126 281 (accept_3_2 25 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 126 281 (Polychromatic418967fa.accept_13_11_9_8_1_1125 24 126
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 126 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 23 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 126 281 (accept_3_2 22 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 126 281 (Polychromatic418967fa.accept_11_10_5_6_1_1842 21 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 126 281 (Polychromatic418967fa.accept_13_7_9_8_1_188 20 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 126 281 (accept_3_2 19 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 126 281 (Polychromatic418967fa.accept_15_3_6_11_1_855 18 126
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 126 281
  (Polychromatic418967fa.accept_10_7_6_1_1_486 17 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 126 281 (accept_3_2 16 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 126 281 (Polychromatic418967fa.accept_13_1_9_8_1_1734 14 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 126 281 (accept_3_2 13 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 126 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 12 126
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 126 281
  (Polychromatic418967fa.accept_4_3_2_1_1_50 11 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 126 281 (accept_3_2 10 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  126 281 (Polychromatic418967fa.accept_15_9_6_11_1_1586 9 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 126 281 (Polychromatic418967fa.accept_19_8_12_15_1_3703 8 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 126 281 (accept_3_2 7 126 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 126 281 (Polychromatic418967fa.accept_19_6_12_15_1_7895 6 126
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 126 281
  (Polychromatic418967fa.accept_10_5_6_1_1_836 5 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 126 281 (accept_3_2 4 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  126 281 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 126 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 126 281 (Polychromatic418967fa.accept_10_2_6_1_1_1296 2 126 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 126 281 (accept_3_2 1 126 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 126
  281))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 125 281 (allA_succ_of_accept 124 125 281 (accept_3_2 124 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 123 125 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 123 125 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 125 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 122 125
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 125 281 (accept_3_2 121 125
  281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 125 281
  (Polychromatic418967fa.accept_9_3_8_2_1_162 120 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 119 125 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 119 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 125 281 (accept_3_2 118 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 117 125 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 117 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 125 281
  (Polychromatic418967fa.accept_8_4_5_1_1_299 116 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 115 125 281 (accept_3_2 115 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  114 125 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 114 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 113 125 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 113 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 125 281 (accept_3_2 112 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 125 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 111 125
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 125 281
  (Polychromatic418967fa.accept_7_5_6_1_1_407 110 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 125 281 (accept_3_2 109 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  108 125 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 108 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 125 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 107 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 125 281 (accept_3_2 106 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 125 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 105 125
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 125 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 104 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 125 281 (accept_3_2 103 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  102 125 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 102 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 101 125 281 (Polychromatic418967fa.accept_11_2_4_6_1_2412 101 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 125 281 (accept_3_2 100 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 125 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 99 125
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 125 281
  (Polychromatic418967fa.accept_15_8_5_11_1_2358 98 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 125 281 (accept_3_2 97 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  96 125 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 96 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 95 125 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 95 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 125 281 (accept_3_2 94 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 125 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 93 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 125 281
  (Polychromatic418967fa.accept_8_4_5_1_1_299 92 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 125 281 (accept_3_2 91 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  90 125 281 (Polychromatic418967fa.accept_11_2_4_6_1_2412 90 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 125 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 89 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 125 281 (accept_3_2 88 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 87 125 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 87 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 125 281
  (Polychromatic418967fa.accept_7_2_6_1_1_73 86 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 85 125 281 (accept_3_2 85 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  84 125 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 84 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 125 281 (Polychromatic418967fa.accept_15_8_5_11_1_2358 83 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 125 281 (accept_3_2 82 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 125 281 (Polychromatic418967fa.accept_15_6_5_11_1_2378 81 125
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 125 281
  (Polychromatic418967fa.accept_19_4_11_15_1_3743 80 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 125 281 (accept_3_2 79 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 125 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 78 125 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 125 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 77 125 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 125 281 (accept_3_2 76 125 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 125 281 (Polychromatic418967fa.accept_7_5_6_1_1_407
  75 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 125 281
  (Polychromatic418967fa.accept_10_4_5_1_1_497 74 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 73 125 281 (accept_3_2 73 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  72 125 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 72 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 125 281 (Polychromatic418967fa.accept_16_7_13_9_1_1653 71 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 125 281 (accept_3_2 70 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 125 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 69 125 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 125 281
  (Polychromatic418967fa.accept_7_5_6_1_1_407 68 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 125 281 (accept_3_2 67 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  66 125 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 66 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 65 125 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 65 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 125 281 (accept_3_2 64 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 125 281 (Polychromatic418967fa.accept_14_7_13_1_1_922 63 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 125 281
  (Polychromatic418967fa.accept_15_2_5_11_1_1563 62 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 125 281 (accept_3_2 61 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  60 125 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 60 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 125 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 59 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 125 281 (accept_3_2 58 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 57 125 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 57 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 125 281
  (Polychromatic418967fa.accept_10_6_5_1_1_482 56 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 125 281 (accept_3_2 55 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  54 125 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 54 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 53 125 281 (Polychromatic418967fa.accept_15_8_5_11_1_2358 53 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 125 281 (accept_3_2 52 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 125 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 51 125 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 125 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 50 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 125 281 (accept_3_2 49 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  48 125 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 48 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 125 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 47 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 125 281 (accept_3_2 46 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 125 281 (Polychromatic418967fa.accept_19_7_11_15_1_2461 45 125 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 125 281
  (Polychromatic418967fa.accept_7_2_6_1_1_73 44 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 125 281 (accept_3_2 43 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  42 125 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 42 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 125 281 (Polychromatic418967fa.accept_9_5_8_2_1_409 41 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 125 281 (accept_3_2 40 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 39 125 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 39 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 125 281
  (Polychromatic418967fa.accept_15_8_5_11_1_2358 38 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 125 281 (accept_3_2 37 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  36 125 281 (Polychromatic418967fa.accept_8_4_5_1_1_299 36 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 125 281 (Polychromatic418967fa.accept_11_2_4_6_1_2412 35 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 125 281 (accept_3_2 34 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 125 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 33 125 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 125 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 32 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 125 281 (accept_3_2 31 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  30 125 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 30 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 125 281 (Polychromatic418967fa.accept_10_9_5_1_1_1325 29 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 125 281 (accept_3_2 28 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 125 281 (Polychromatic418967fa.accept_31_27_1_2_1_17252 27 125
  281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 125 281
  (Polychromatic418967fa.accept_7_5_6_1_1_407 26 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 125 281 (accept_3_2 25 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  24 125 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 24 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 125 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 23 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 125 281 (accept_3_2 22 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 125 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 21 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 125 281
  (Polychromatic418967fa.accept_8_4_5_1_1_299 20 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 19 125 281 (accept_3_2 19 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  18 125 281 (Polychromatic418967fa.accept_23_18_10_5_1_14093 18 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 17 125 281 (Polychromatic418967fa.accept_15_2_5_11_1_1563 17 125 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 125 281 (accept_3_2 16 125 281
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 125 281 (Polychromatic418967fa.accept_9_6_8_2_1_410
  15 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 125 281
  (Polychromatic418967fa.accept_9_5_8_2_1_409 14 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 125 281 (accept_3_2 13 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  12 125 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 125 281 (Polychromatic418967fa.accept_21_11_20_8_1_8403 11 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 125 281 (accept_3_2 10 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 125 281 (Polychromatic418967fa.accept_7_2_6_1_1_73 9 125 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 125 281
  (Polychromatic418967fa.accept_15_8_5_11_1_2358 8 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 7 125 281 (accept_3_2 7 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6
  125 281 (Polychromatic418967fa.accept_9_6_8_2_1_410 6 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 125 281 (Polychromatic418967fa.accept_7_5_6_1_1_407 5 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 125 281 (accept_3_2 4 125 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 3 125 281 (Polychromatic418967fa.accept_9_3_8_2_1_162 3 125 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 125 281
  (Polychromatic418967fa.accept_7_2_6_1_1_73 2 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 1 125 281 (accept_3_2 1 125 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 125
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 124 281 (allA_of_3_0 124 124 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 123 281
  (allA_succ_of_accept 122 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 122 123 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 123 281 (accept_3_2 121 123 281 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 120 123 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 120 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 123 281
  (Polychromatic418967fa.accept_13_2_6_8_1_1092 119 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 123 281 (accept_3_2 118 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  117 123 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 117 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 116 123 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 116 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 123 281 (accept_3_2 115 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 114 123 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 123 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 113 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 112 123 281 (accept_3_2 112 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  111 123 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 111 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 110 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 123 281 (accept_3_2 109 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 108 123 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 108 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 123 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 107 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 123 281 (accept_3_2 106 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  105 123 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 105 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 123 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 104 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 123 281 (accept_3_2 103 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 123 281
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 123 281
  (Polychromatic418967fa.accept_7_3_4_1_1_71 101 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 100 123 281 (accept_3_2 100 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  99 123 281 (Polychromatic418967fa.accept_17_14_4_9_1_2792 99 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 98 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 123 281 (accept_3_2 97 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 96 123 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 96 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 123 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 95 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 94 123 281 (accept_3_2 94 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  93 123 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 93 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 123 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 92 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 123 281 (accept_3_2 91 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 90 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 123 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 89 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 123 281 (accept_3_2 88 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  87 123 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 87 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 86 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 86 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 123 281 (accept_3_2 85 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 84 123 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 84 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 123 281
  (Polychromatic418967fa.accept_15_8_3_11_1_849 83 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 123 281 (accept_3_2 82 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  81 123 281 (Polychromatic418967fa.accept_11_4_2_6_1_389 81 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 80 123 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 80 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 123 281 (accept_3_2 79 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 123 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 77 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 123 281 (accept_3_2 76 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  75 123 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 75 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 74 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 74 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 123 281 (accept_3_2 73 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 123 281 (Polychromatic418967fa.accept_10_2_3_1_1_481 72 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 123 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 71 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 123 281 (accept_3_2 70 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  69 123 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 69 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 123 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 68 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 123 281 (accept_3_2 67 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 66 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 123 281
  (Polychromatic418967fa.accept_17_14_4_9_1_2792 65 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 123 281 (accept_3_2 64 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  63 123 281 (Polychromatic418967fa.accept_13_11_6_8_1_1121 63 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 62 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 123 281 (accept_3_2 61 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 60 123 281 (Polychromatic418967fa.accept_14_4_11_1_1_940 60 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 123 281
  (Polychromatic418967fa.accept_7_3_4_1_1_71 59 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 123 281 (accept_3_2 58 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  57 123 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 57 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 123 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 56 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 123 281 (accept_3_2 55 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 123 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 53 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 52 123 281 (accept_3_2 52 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  51 123 281 (Polychromatic418967fa.accept_15_6_3_11_1_848 51 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 50 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 123 281 (accept_3_2 49 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 48 123 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 48 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 123 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 47 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 123 281 (accept_3_2 46 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  45 123 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 45 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 123 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 44 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 123 281 (accept_3_2 43 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 123 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 41 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 123 281 (accept_3_2 40 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  39 123 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 39 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 38 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 123 281 (accept_3_2 37 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 123 281 (Polychromatic418967fa.accept_15_6_3_11_1_848 36 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 123 281
  (Polychromatic418967fa.accept_9_8_6_2_1_744 35 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 123 281 (accept_3_2 34 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  33 123 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 33 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 123 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 32 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 123 281 (accept_3_2 31 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 123 281
  (Polychromatic418967fa.accept_15_14_3_11_1_850 29 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 123 281 (accept_3_2 28 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  27 123 281 (Polychromatic418967fa.accept_13_1_6_8_1_208 27 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 26 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 123 281 (accept_3_2 25 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 24 123 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 24 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 123 281
  (Polychromatic418967fa.accept_9_5_6_2_1_161 23 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 123 281 (accept_3_2 22 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  21 123 281 (Polychromatic418967fa.accept_9_3_6_2_1_160 21 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 20 123 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 20 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 123 281 (accept_3_2 19 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 123 281
  (Polychromatic418967fa.accept_7_3_4_1_1_71 17 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 123 281 (accept_3_2 16 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  15 123 281 (Polychromatic418967fa.accept_11_4_2_6_1_389 15 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 14 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 123 281 (accept_3_2 13 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 123 281 (Polychromatic418967fa.accept_7_5_4_1_1_412 12 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 123 281
  (Polychromatic418967fa.accept_13_11_6_8_1_1121 11 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 123 281 (accept_3_2 10 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9
  123 281 (Polychromatic418967fa.accept_12_9_3_5_1_423 9 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 8 123 281 (Polychromatic418967fa.accept_6_2_3_5_1_26 8 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 123 281 (accept_3_2 7 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 6 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 123 281 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 123 281
  (Polychromatic418967fa.accept_7_5_4_1_1_412 5 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 123 281 (accept_3_2 4 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3
  123 281 (Polychromatic418967fa.accept_7_3_4_1_1_71 3 123 281 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 2 123 281 (Polychromatic418967fa.accept_4_2_3_1_1_2 2 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 123 281 (accept_3_2 1 123 281 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_one 123
  281)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (Polychromatic418967fa.branch_281_segment_000)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


